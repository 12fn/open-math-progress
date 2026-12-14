import R5ap
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}
open RootMoment (drift_split recips_upper worst)

open RootMoment (Grid coef coef_pos major var_max var_nn)
variable {Q P₀ : ℕ}
def tariff (k : ℕ) := 64*coef k*100000000^(2*k)

theorem tariff_pos (k : ℕ) : 0 < tariff k := by
  unfold tariff
  have := coef_pos k
  positivity

theorem rare_cap (hg : Grid Q U (2*k)) (hp : 0 < P₀) (hs : S ⊆ pool P₀ Q)
    (ht : T ⊆ range U) (he : ∀ n ∈ T, 0.00000001 ≤ drift S n) :
    T.card * (P₀:ℝ)^k ≤ tariff k * U := by
  have h₁ : S ⊆ primes Q := by
    rw [Uniform.pool_sdiff] at hs; exact hs.trans sdiff_subset
  have h₂ : S ⊆ Ioc P₀ Q := by
    intro p h
    obtain ⟨_,_,ha,hb⟩ := mem_pool.mp (hs h)
    exact mem_Ioc.mpr ⟨hb,ha⟩
  have hl : ∑ _n ∈ T, (0.00000001:ℝ)^(2*k) ≤ ∑ n ∈ range U, drift S n^(2*k) := by
    apply (sum_le_sum fun n hn => pow_le_pow_left₀ (by norm_num) (he n hn) (2*k)).trans
    exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => (even_two_mul k).pow_nonneg _
  have ha := (hl.trans (major hg h₁)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (var_nn _) (var_max hp h₂) k)
    (mul_nonneg (by positivity) (coef_pos _).le))
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)] at ha
  rw [show (0.00000001:ℝ) = 1/100000000 by norm_num,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ha
  exact ha.trans_eq (by unfold tariff; ring)

def useful := Ico 692 10811
def order (j : ℕ) := if j < 1000 then 6 else if j < 2000 then 4 else if j < 4500 then 2 else 1
def cap (j : ℕ) := max 14441 ((j+1)*(2*order j))

theorem cap_low (j : ℕ) : 14441 ≤ cap j := le_max_left ..

theorem cap_high (hj : j ∈ useful) : cap j ≤ 10812 + j*order j := by
  have := mem_Ico.mp hj
  unfold cap order
  split_ifs <;> omega

theorem cap_grid (hr : 0 < r) (j : ℕ) :
    Grid (r^(j+1)) (r^cap j) (2*order j) := by
  refine ⟨pow_pos hr _,?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hr (le_max_right ..)

def spikes (r j : ℕ) :=
  (range (r^14441)).filter fun n => 0.00000001 < drift (slice r j) n

theorem spikes_small (hr : 0 < r) (hj : j ∈ useful) :
    ((spikes r j).card:ℝ) ≤ tariff (order j)*r^10812 := by
  have ht : spikes r j ⊆ range (r^cap j) :=
    (filter_subset ..).trans (range_mono (Nat.pow_le_pow_right hr (cap_low j)))
  have hh : slice r j ⊆ pool (r^j) (r^(j+1)) := Subset.refl _
  have he := rare_cap (cap_grid hr j) (pow_pos hr j) hh ht
    (fun _ h => (mem_filter.mp h).2.le)
  push_cast at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)^j)^order j)
  apply he.trans
  rw [mul_assoc,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hr :
    (1:ℝ) ≤ r) (cap_high hj)) (tariff_pos _).le


end
end Calibrated



end A262954
