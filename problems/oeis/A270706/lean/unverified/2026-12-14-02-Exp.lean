import Collision

namespace A270706

open Finset
open scoped ComplexConjugate
noncomputable section

def wave (x : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*x)

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

lemma wave_nat_mul (n : ℕ) (x : ℝ) : wave (n*x) = wave x ^ n := by
  unfold wave
  push_cast
  rw [←Complex.exp_nat_mul]
  congr 1
  ring

lemma conj_wave (x : ℝ) : conj (wave x) = wave (-x) := by
  unfold wave
  rw [←Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

lemma wave_one_iff (x : ℝ) : wave x = 1 ↔ ∃ m : ℤ, x = m := by
  rw [wave,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    apply mul_left_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero :
        (2:ℂ)*Real.pi*Complex.I ≠ 0)
    rw [hk]
    ring
  · rintro ⟨k,rfl⟩
    exact ⟨k,by push_cast; ring⟩

lemma wave_frac_iff {q : ℕ} (hq : 0 < q) (x : ℤ) :
    wave ((x:ℝ)/q) = 1 ↔ (q:ℤ) ∣ x := by
  rw [wave_one_iff]
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  constructor
  · rintro ⟨k,hk⟩
    rw [div_eq_iff hp.ne',mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    field_simp

lemma wave_sum {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ i ∈ range q, wave (i * ((x:ℝ)/q))) =
    if (q:ℤ) ∣ x then (q:ℂ) else 0 := by
  simp_rw [wave_nat_mul]
  split
  · rename_i hd
    rw [(wave_frac_iff hq x).mpr hd]
    simp
  · rename_i hd
    have h := (wave_frac_iff hq x).not.mpr hd
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul,←wave_nat_mul,mul_div_cancel₀ _ hp.ne',zero_mul,sub_eq_zero]
    exact (wave_one_iff _).mpr ⟨_,rfl⟩

lemma wave_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    ((‖∑ x ∈ s, wave (f x)‖^2:ℝ):ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, wave (f x - f y) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum,conj_wave,←wave_add,sub_eq_add_neg]


def quarticSum (X A P q i : ℕ) : ℂ :=
  ∑ x ∈ range X, wave ((i:ℝ) * (-(G (A+P*x):ℝ)/q))

lemma quartic_energy {q : ℕ} (hq : 0 < q) (X A P : ℕ) :
    (∑ i ∈ range q, ‖quarticSum X A P q i‖^2) =
      (q:ℝ)*∑ x ∈ range X, (((range X).filter fun y =>
        G (A+P*y) ≡ G (A+P*x) [MOD q]).card:ℝ) := by
  apply Complex.ofReal_injective
  simp only [quarticSum,Complex.ofReal_sum,wave_sq,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,card_filter,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Nat.modEq_iff_dvd]
  let z : ℤ := (G (A+P*y) : ℤ) - G (A+P*x)
  have he (i : ℕ) : (i:ℝ)*(-(G (A+P*x):ℝ)/q) - i*(-(G (A+P*y):ℝ)/q) =
      i*((z:ℝ)/q) := by unfold z; push_cast; ring
  simp_rw [he]
  simp only [wave_sum hq,show z = -((G (A+P*x):ℤ)-G (A+P*y)) by unfold z; ring, dvd_neg]
  split <;> simp

lemma quartic_energy_bound {q P L : ℕ} (hc : (4*P).Coprime q)
    (hL : 0 < L) (hl : L^10 ≤ q) (X A : ℕ) :
    (∑ i ∈ range q, ‖quarticSum X A P q i‖^2) ≤
      (q:ℝ)*X*(4*((X/L:ℕ)+1:ℝ)) := by
  have hp := lt_of_lt_of_le (pow_pos hL _) hl
  rw [quartic_energy hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := sum_le_sum (s := range X) (fun x _ =>
    fibre_bound (X := X) (A := A) hc hL hl (G (A+P*x)))
  rw [sum_const,smul_eq_mul,card_range] at hh
  exact_mod_cast hh

end
end A270706
