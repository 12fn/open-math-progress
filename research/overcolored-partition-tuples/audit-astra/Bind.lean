import Main
/- Independent statement checks for the nine specializations of equation (1.2).
   F is given directly by finite Euler products through the coefficient in question.
   No modular reductions are used in the identification with the integer series. -/
namespace Audit
open PowerSeries
noncomputable section
set_option maxHeartbeats 1200000

abbrev Z := PowerSeries ℤ

def F (d : ℕ) : Z :=
  mk fun n => coeff n (∏ j ∈ Finset.range (n/d), (1-(X:Z)^(d*(j+1))))

lemma idF (d : ℕ) (hd : d ≠ 0) : F d = expand d hd OC.euler := by
  ext n
  have aux : (∏ j ∈ Finset.range (n/d), (1-(X:Z)^(d*(j+1)))) =
      expand d hd (∏ j ∈ Finset.range (n/d), (1-(X:Z)^(j+1))) := by
    simp only [map_prod, map_sub, map_one, map_pow, expand_X, pow_mul]
  rw [F, coeff_mk, aux, coeff_expand, coeff_expand, OC.euler, coeff_mk]

lemma f1 : F 1 = OC.euler := by rw [idF 1 one_ne_zero,expand_one_apply]
lemma f2 : F 2 = OC.f2 := by exact idF 2 (by decide +kernel)
lemma f4 : F 4 = OC.f4 := by
  rw [idF 4 (by decide +kernel),OC.f4,OC.f2,← expand_mul]
lemma nonzero (d : ℕ) : F d ≠ 0 := by
  intro h
  have t := congrArg (coeff 0) h
  simp [F] at t

lemma identify (r s k : ℕ) (y : Z) :
    y * F 1^(2*(s*k)) * F 2^(2*(r*k)) * F 4^(s*k) = F 2^(3*(s*k)) * F 4^(r*k)
    ↔ y = OC.B r s k := by
  rw [f1,f2,f4,mul_assoc y, mul_assoc y]
  change y * OC.den r s k = OC.num r s k ↔ _
  have dn : OC.den r s k ≠ 0 := by
    intro h
    have e := OC.denconst r s k
    simp [h] at e
  have eq : OC.B r s k * OC.den r s k = OC.num r s k := by
    rw [OC.B,mul_assoc,mul_comm (invOfUnit _ _),mul_invOfUnit _ _ (OC.denconst r s k),mul_one]
  exact ⟨fun h => mul_right_cancel₀ dn (h.trans eq.symm),fun h => h.symm ▸ eq⟩

def Both (y : Z) (p q : ℕ) := ∀ n : ℕ,
    (5:ℤ) ∣ coeff (25*n+p) y ∧ (5:ℤ) ∣ coeff (25*n+q) y

lemma I (r s k : ℕ) (h : (r,s,k) ∈ OC.first) : Both (OC.B r s k) 10 15 := by
  intro n
  exact ⟨Int.modEq_zero_iff_dvd.mp ((OC.conjecture71 n).1 r s k h),
         Int.modEq_zero_iff_dvd.mp ((OC.reflected n).1 r s k h)⟩
lemma II (r s k : ℕ) (h : (r,s,k) ∈ OC.second) : Both (OC.B r s k) 20 5 := by
  intro n
  exact ⟨Int.modEq_zero_iff_dvd.mp ((OC.conjecture71 n).2 r s k h),
         Int.modEq_zero_iff_dvd.mp ((OC.reflected n).2 r s k h)⟩

-- Multiplying the simplified equation by the common canceled factor is reversible.
lemma cancel (a b : ℕ) (x y : Z) :
    x = y ↔ x * (F 2^a * F 4^b) = y * (F 2^a * F 4^b) :=
  (mul_left_inj' (mul_ne_zero (pow_ne_zero a (nonzero 2)) (pow_ne_zero b (nonzero 4)))).symm

theorem check1 (y : Z) :
    (y * F 1^8 * F 2^8 = F 4^6 ↔ y = OC.B 5 2 2) ∧
    (y * F 1^8 * F 2^8 = F 4^6 → Both y 10 15) := by
  have he : y * F 1^8 * F 2^8 = F 4^6 ↔ y = OC.B 5 2 2 := by
    rw [← identify, cancel 12 4]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact I 5 2 2 (by simp [OC.first])

theorem check2 (y : Z) :
    (y * F 1^40 = F 2^20 ↔ y = OC.B 4 4 5) ∧
    (y * F 1^40 = F 2^20 → Both y 10 15) := by
  have he : y * F 1^40 = F 2^20 ↔ y = OC.B 4 4 5 := by
    rw [← identify, cancel 40 20]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact I 4 4 5 (by simp [OC.first])

theorem check3 (y : Z) :
    (y * F 1^8 * F 4^2 = F 2^8 ↔ y = OC.B 1 2 2) ∧
    (y * F 1^8 * F 4^2 = F 2^8 → Both y 10 15) := by
  have he : y * F 1^8 * F 4^2 = F 2^8 ↔ y = OC.B 1 2 2 := by
    rw [← identify, cancel 4 2]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact I 1 2 2 (by simp [OC.first])

theorem check4 (y : Z) :
    (y * F 1^12 * F 2^18 = F 4^12 ↔ y = OC.B 3 1 6) ∧
    (y * F 1^12 * F 2^18 = F 4^12 → Both y 10 15) := by
  have he : y * F 1^12 * F 2^18 = F 4^12 ↔ y = OC.B 3 1 6 := by
    rw [← identify, cancel 18 6]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact I 3 1 6 (by simp [OC.first])

theorem check5 (y : Z) :
    (y * F 1^10 * F 2^25 = F 4^15 ↔ y = OC.B 4 1 5) ∧
    (y * F 1^10 * F 2^25 = F 4^15 → Both y 10 15) := by
  have he : y * F 1^10 * F 2^25 = F 4^15 ↔ y = OC.B 4 1 5 := by
    rw [← identify, cancel 15 5]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact I 4 1 5 (by simp [OC.first])

theorem check6 (y : Z) :
    (y * F 1^12 * F 2^2 = F 4^4 ↔ y = OC.B 5 3 2) ∧
    (y * F 1^12 * F 2^2 = F 4^4 → Both y 20 5) := by
  have he : y * F 1^12 * F 2^2 = F 4^4 ↔ y = OC.B 5 3 2 := by
    rw [← identify, cancel 18 6]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact II 5 3 2 (by simp [OC.second])

theorem check7 (y : Z) :
    (y * F 1^50 * F 4^5 = F 2^35 ↔ y = OC.B 4 5 5) ∧
    (y * F 1^50 * F 4^5 = F 2^35 → Both y 20 5) := by
  have he : y * F 1^50 * F 4^5 = F 2^35 ↔ y = OC.B 4 5 5 := by
    rw [← identify, cancel 40 20]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact II 4 5 5 (by simp [OC.second])

theorem check8 (y : Z) :
    (y * F 1^12 * F 4^4 = F 2^14 ↔ y = OC.B 1 3 2) ∧
    (y * F 1^12 * F 4^4 = F 2^14 → Both y 20 5) := by
  have he : y * F 1^12 * F 4^4 = F 2^14 ↔ y = OC.B 1 3 2 := by
    rw [← identify, cancel 4 2]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact II 1 3 2 (by simp [OC.second])

theorem check9 (y : Z) :
    (y * F 1^18 * F 2^45 = F 4^27 ↔ y = OC.B 4 1 9) ∧
    (y * F 1^18 * F 2^45 = F 4^27 → Both y 20 5) := by
  have he : y * F 1^18 * F 2^45 = F 4^27 ↔ y = OC.B 4 1 9 := by
    rw [← identify, cancel 27 9]
    ring_nf
  refine ⟨he,fun h => ?_⟩
  rw [he.mp h]
  exact II 4 1 9 (by simp [OC.second])

#print axioms check1
#print axioms check2
#print axioms check3
#print axioms check4
#print axioms check5
#print axioms check6
#print axioms check7
#print axioms check8
#print axioms check9
end
end Audit
