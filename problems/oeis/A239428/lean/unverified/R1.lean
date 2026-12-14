import Tent
namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def unitFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
noncomputable def base (K : ℕ) := ∏ p ∈ K.primesLE, unitFactor p

theorem unit_pos {p : ℕ} (hp : p.Prime) : 0 < unitFactor p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

theorem base_pos (K : ℕ) : 0 < base K := prod_pos fun _ h => unit_pos (mem_primesLE.mp h).2

theorem base_sq (K : ℕ) : base K ^ 2 = factor K := by
  rw [base,← prod_pow]; rfl

theorem base_lower {K : ℕ} (hk : 8 ≤ K) :
    base 8 ≤ 4 * (1+10*log K) * base K := by
  have hh := factor_lower hk
  rw [← base_sq,← base_sq] at hh
  have h₁ := base_pos K
  have h₂ := Real.log_natCast_nonneg K
  have h₃ : 0 ≤ 4 * (1+10*log K) * base K := by positivity
  nlinarith only [hh,h₃]

noncomputable def v3 (p : ℕ) : ℝ := 3/((p:ℝ)-3)

theorem v3_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v3 p ∧ v3 p ≤ 1 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  unfold v3
  exact ⟨div_pos (by norm_num) (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-3)).mpr (by linarith)⟩

theorem euler3 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v3 p) * unitFactor p ^ 3 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-3 := by linarith
  unfold v3 unitFactor
  field_simp
  nlinarith

theorem removed_from_weight {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime)
    (hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2) :
    1/2 ≤ ∏ p ∈ D, unitFactor p := by
  have he := euler_drop hp
  have hu : (∏ p ∈ D, euler p^2) ≤ ∏ p ∈ D, unitFactor p := by
    apply prod_le_prod (fun _ _ => sq_nonneg _)
    intro p h
    have hl := (unit_pos (hp p h)).le
    have hh : unitFactor p ≤ 1 := sub_le_self _ (by positivity)
    change (unitFactor p ^ 2)^2 ≤ _
    exact (pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hl hh) (by decide : 2 ≠ 0)).trans
      (pow_le_of_le_one hl hh (by decide : 2 ≠ 0))
  exact le_trans (by linarith only [hr] : (1:ℝ)/2 ≤ 1-∑ p ∈ D, 4/(p:ℝ)) (he.trans hu)

theorem removed {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K)
    (hc : 8*(primes K Y \ P).card ≤ K) :
    1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p := by
  let D := primes K Y \ P
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by norm_num) hK
          (by exact_mod_cast (prime_info.mp (mem_sdiff.mp hp).1).2.1.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
        linarith
  have hp : ∀ p ∈ D, p.Prime := fun _ h => (prime_info.mp (mem_sdiff.mp h).1).1
  exact removed_from_weight hp hr
end A239428.Triple
