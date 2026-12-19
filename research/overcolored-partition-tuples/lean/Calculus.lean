import Base

noncomputable section
namespace OC
open PowerSeries
set_option maxHeartbeats 1200000

/-- The reciprocal of the eighth power of the signed theta when evaluated at u^8. -/
def P (z : S) := 1-z+z^2

structure Pair (a u : S) : Prop where
  ca : constantCoeff a = 1
  cu : constantCoeff u = 1
  lu : coeff 1 u = 2
  step : E a = a*u
  dup : 2 * u^2 * E (u^4) = 1+u^4

structure Law (a u : S) : Prop where
  inv : a^8 * P (u^8) = 1
  da : D a = a^13 * (u^8-1) * 2 * u^8 * (1-2*u^8)
  du : D u = a^12 * u * (u^8-1) * 2 * P (u^8)

lemma Pair.invariant {a u : S} (p : Pair a u) : a^8 * P (u^8) = 1 := by
  apply fixed
  · have h := p.dup
    have e : u^8 * P ((E (u^4))^2) = P (u^8) := by
      calc
        _ = u^8 - 4*u^4*(2*u^2*E (u^4))^2 + (2*u^2*E (u^4))^4 := by
          unfold P
          grind only
        _ = _ := by rw [h]; unfold P; grind only
    have hh : E (u^8) = (E (u^4))^2 := by rw [← map_pow, ← pow_mul]
    unfold P at *
    rw [map_mul, map_pow, p.step, mul_pow, mul_assoc, map_add, map_sub, map_one,
        map_pow E _ 2, hh, e]
  · simp [P,p.ca,p.cu]

/-- The true and proposed logarithmic derivatives obey one doubling equation.
Their linear terms agree, so the order argument in Base gives uniqueness. -/
lemma Pair.logDer {a u : S} (p : Pair a u) :
    D u = u * (2*a^4*(u^8-1)) := by
  let L := u⁻¹ * D u
  let M := 2*a^4*(u^8-1)
  have hl : D u = u * L := by
    unfold L
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [p.cu]; exact one_ne_zero), one_mul]
  have hd := p.dup
  have el : 4*(1+u^4)*E L = (u^4-1)*L := by
    have h := congrArg D hd
    simp only [Dmul, Dnum 2, Dpow, Dexp, Dadd, Done, hl, map_mul, map_pow] at h
    norm_num at h
    rw [map_pow] at hd
    grind only
  have em : 4*(1+u^4)*E M = (u^4-1)*M := by
    have e : u^4 * E (u^8) = 4*(1+u^4)^2 := by
      rw [← hd, map_pow, map_pow]
      grind only
    unfold M
    rw [map_mul, map_mul, map_ofNat, map_pow, p.step, map_sub, map_one]
    grind only
  have lu4 : coeff 1 (u^4) = 3 := by
    simp only [show 4 = 2+2 by rfl, pow_add, sq, coeff_one_mul, map_mul, p.cu, p.lu]
    decide +kernel
  have lu8 : coeff 1 (u^8) = 1 := by
    rw [show 8 = 4+4 by rfl, pow_add, coeff_one_mul, lu4, map_pow, p.cu]
    decide +kernel
  have eql : L-M = 0 := by
    refine unique (s := 4*(1+u^4)) (t := u^4-1) ?_ ?_ ?_ ?_ ?_
    · rw [map_sub, mul_sub, el, em, ← mul_sub]
    · simp only [map_mul, map_ofNat, map_add, map_pow, map_one, p.cu]; decide +kernel
    · simp [p.cu]
    · rw [map_sub, lu4, coeff_one]; decide +kernel
    · have cl : constantCoeff L = 0 := by simp [L,D]
      have ll : coeff 1 L = 2 := by
        have eq := congrArg (coeff 1) hl
        rw [coeffD, coeff_one_mul, cl, p.cu, p.lu] at eq
        simpa using eq.symm
      unfold M
      rw [map_sub, ll, coeff_one_mul, map_sub, map_one, map_pow, p.cu,
          one_pow, sub_self, mul_zero, map_sub, lu8, coeff_one, map_mul, map_ofNat,
          map_pow, p.ca]
      decide +kernel
  exact hl.trans (congrArg (u * ·) (sub_eq_zero.mp eql))

lemma Pair.law {a u : S} (p : Pair a u) : Law a u := by
  have h := p.invariant
  have du := p.logDer
  refine ⟨h, ?_, ?_⟩
  · have he := congrArg D h
    unfold P at he
    simp only [Dmul,Dpow,Dadd,Dsub,Done,du] at he
    norm_num at he
    unfold P at h
    grind only
  · rw [du]
    calc
      _ = u * (2*a^4*(u^8-1)) * (a^8 * P (u^8)) := by rw [h, mul_one]
      _ = _ := by ring
end OC
