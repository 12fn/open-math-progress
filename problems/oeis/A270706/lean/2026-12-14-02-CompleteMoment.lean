import TensorLocal
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def ratio := 1/(2:ℝ)^(3/200:ℝ)
def primeCost := 16*∑' k : ℕ, ratio^k

lemma ratio_ok : 0 ≤ ratio ∧ ratio < 1 := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))⟩

lemma primeCost_pos : 0 ≤ primeCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun i => pow_nonneg ratio_ok.1 i)

lemma gain_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ q ∈ (p^m).divisors, gain q ≤ primeCost := by
  rw [Nat.sum_divisors_prime_pow hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one ratio_ok.1 ratio_ok.2).sum_le_tsum (range (m+1))
      (fun i _ => pow_nonneg ratio_ok.1 i)) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [ratio,div_pow,one_pow,mul_one_div,gain,Nat.cast_pow]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm (3/200:ℝ),Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  gcongr
  exact_mod_cast hp.two_le

lemma prime_bound {p : ℕ} (hp : p.Prime) (s m : ℕ) :
    moment s (p^m) ≤ 1+primeCost^s*rateP p := by
  have hp0 := hp.pos
  let t : Fin s → ℕ := fun _ => 1
  have ht : t ∈ box s (p^m) := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨one_dvd _,(pow_pos hp0 _).ne'⟩
  have he : avg (p^m) (tensor t) = 1 := by
    rw [show tensor t = fun _ => 1 by funext n; exact tensor_one n]
    exact avg_const (by positivity) _
  have hs : ∑ u ∈ box s (p^m), (∏ a, gain (u a)) = (∑ q ∈ (p^m).divisors, gain q)^s :=
    (sum_pow' _ gain s).symm
  rw [moment,←add_sum_erase _ _ ht,he,abs_one]
  apply add_le_add_right
  apply (sum_le_sum fun u hu => local_estimate hp (mem_erase.mp hu).2 (mem_erase.mp hu).1).trans
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold rateP; positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by
    intros; exact prod_nonneg fun i _ => gain_nonneg _))
  rw [hs]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => gain_nonneg _) (gain_sum hp m) _

lemma moment_factor {m : ℕ} (hm : 0 < m) (s : ℕ) :
    moment s m ≤ ∏ p ∈ m.primeFactors, (1+primeCost^s*rateP p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [h1,moment_one]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hp' : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
    have hp0 : 0 < p^(k+1) := by omega
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
    rw [moment_mul hp0 hr (hc.pow_left _),Nat.primeFactors_mul hp0.ne' hr.ne',
      Nat.primeFactors_prime_pow (by omega) hp,singleton_union,prod_insert hpr]
    exact mul_le_mul (prime_bound hp _ _) (ih r (lt_mul_of_one_lt_left hr hp') hr)
      (moment_nonneg ..) ((moment_nonneg ..).trans (prime_bound hp s (k+1)))

def constant (s : ℕ) := Real.exp (primeCost^s * ∑' i : ℕ, rateP i)

theorem moment_bound {m : ℕ} (hm : 0 < m) (s : ℕ) : moment s m ≤ constant s := by
  have ht : Summable rateP := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hn (p) : 0 ≤ rateP p := by unfold rateP; positivity
  have hc := primeCost_pos
  apply (moment_factor hm s).trans
  calc
    _ ≤ ∏ p ∈ m.primeFactors, Real.exp (primeCost^s*rateP p) := by
      apply prod_le_prod
      · intro p _; have := hn p; positivity
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [←Real.exp_sum,←mul_sum,constant,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => hn i)) (by positivity)

end
end Moment
end A270706
