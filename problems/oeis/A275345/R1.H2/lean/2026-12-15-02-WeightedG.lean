import CardG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {a b : ℕ}

def Weighs (p : ℕ) (Q : ℤ[X]) (n : ℕ) :=
  (∀ i, Q.coeff i ≠ 0 → n ≤ p*padicValInt p (Q.coeff i)+i) ∧
  ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n

lemma weigh_exists (p : ℕ) (h : Q.coeff 0 ≠ 0) : ∃ n, Weighs p Q n := by
  let B := fun n => ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n
  have hex : ∃ n, B n := ⟨_,0,h,rfl⟩
  classical
  exact ⟨Nat.find hex,fun i hi => Nat.find_min' hex ⟨i,hi,rfl⟩,Nat.find_spec hex⟩

lemma Weighs.norm_eq (h : Weighs p Q a) :
    gaussNorm (localNorm p p (Fact.out : p.Prime).pos) (1/(p : ℝ)) Q =
      (1/(p : ℝ))^a := by
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) ≤ 1 := by rw [one_div]; exact (inv_lt_one_of_one_lt₀ h1).le
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm (localNorm p p hp) (1/(p : ℝ)) Q
    rw [hi]
    by_cases hz : Q.coeff i = 0
    · rw [hz,map_zero,zero_mul]; positivity
    rw [local_formula hp hz,← pow_add]
    exact pow_le_pow_of_le_one hc.le hcl (h.1 i hz)
  · obtain ⟨j,hj,hj'⟩ := h.2
    have hh := le_gaussNorm (localNorm p p hp) Q hc.le j
    rwa [local_formula hp hj,← pow_add,hj'] at hh

lemma Weighs.mul (h : Weighs p Q a) (k : Weighs p R b)
    (hq : Q.coeff 0 ≠ 0) (hr : R.coeff 0 ≠ 0) : Weighs p (Q*R) (a+b) := by
  obtain ⟨n,hn⟩ := weigh_exists p (Q := Q*R) (by rw [coeff_mul_zero_idx]; exact mul_ne_zero hq hr)
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1
  have he := hn.norm_eq
  rw [gaussNorm_mul (local_ultra hp) hc,h.norm_eq,k.norm_eq,← pow_add] at he
  exact (pow_right_strictAnti₀ hc hcl).injective he ▸ hn

lemma Weighs.top (h : Weighs p Q a) (hm : Q.Monic) : a ≤ Q.natDegree := by
  have he := h.1 Q.natDegree (by rw [hm.coeff_natDegree]; decide)
  rw [hm.coeff_natDegree,padicValInt.eq_zero_of_not_dvd (by
    exact_mod_cast (Fact.out : p.Prime).not_dvd_one),mul_zero,zero_add] at he
  exact he


lemma ord_power {x : ℤ} (hx : x ≠ 0) {k : ℕ} :
    (p : ℤ)^k ∣ x ↔ k ≤ padicValInt p x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hx)]
  rfl

lemma Weighs.low (h : Weighs p Q a) {k i : ℕ} (hl : p*k+i < a+p) :
    (p : ℤ)^k ∣ Q.coeff i := by
  by_cases hn : Q.coeff i = 0
  · rw [hn]; exact dvd_zero _
  rw [ord_power hn]
  by_contra! he
  have hv := Nat.mul_le_mul_left p (show padicValInt p (Q.coeff i)+1 ≤ k from he)
  rw [mul_add,mul_one] at hv
  have := h.1 i hn
  omega

lemma Weighs.red_dvd (h : Weighs p Q a) : X^a ∣ red p Q := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using h.low (k := 1) (i := i) (by omega)

lemma Weighs.shift_floor {s : Multiset ℕ} (h : Weighs p (shifted s) a) :
    s.sum+1 ≤ a+p := by
  obtain ⟨i,hi,he⟩ := h.2
  have hl : (s.sum-i)/p ≤ padicValInt p ((shifted s).coeff i) := by
    rw [← ord_power hi]
    apply dvd_trans _ (shifted_dvd s i)
    exact_mod_cast ((Fact.out : p.Prime).pow_dvd_iff_le_factorization
      (Nat.factorial_ne_zero (s.sum-i))).mpr (fact_ge_div (s.sum-i))
  have hl' := Nat.mul_le_mul_left p hl
  have hlt := Nat.lt_mul_div_succ (s.sum-i) (Fact.out : p.Prime).pos
  rw [mul_add,mul_one] at hlt
  omega

lemma val_neg_factorial {d : ℕ} (hd : d < p^2) :
    padicValInt p (-(d.factorial : ℤ)) = d/p := by
  rw [padicValInt,Int.natAbs_neg,Int.natAbs_natCast,
    ← Nat.factorization_def _ (Fact.out : p.Prime),
    Nat.factorization_factorial (Fact.out : p.Prime)
      (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hd)]
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]

end
end Granvik
