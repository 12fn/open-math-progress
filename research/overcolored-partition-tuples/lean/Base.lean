import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Formal power series over the prime field. -/
noncomputable section
namespace OC
open PowerSeries
abbrev F := ZMod 5
abbrev S := PowerSeries F
instance : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
instance seriesChar : CharP S 5 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide +kernel : Nat.Prime 5)).2
  change (5 : S) = 0
  rw [← map_ofNat (C (R := F)) 5, show (5:F) = 0 by decide +kernel, map_zero]

/-- Substitute X² for X. -/
def E := expand (R := F) 2 (by decide +kernel)
def D (f : S) : S := X * derivative F f

lemma fifth (f : S) : f^5 = expand 5 (by decide +kernel) f := by
  have h : frobenius F 5 = RingHom.id F := RingHom.ext (fun x => ZMod.pow_card x)
  have h' := MvPowerSeries.map_frobenius_expand 5 (by decide +kernel) (f := f)
  rw [h, MvPowerSeries.map_id] at h'
  exact h'.symm

lemma coeffD (n : ℕ) (f : S) : coeff n (D f) = (n : F) * coeff n f := by
  cases n with
  | zero => simp [D]
  | succ n => rw [D, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma Dmul (a b : S) : D (a*b) = D a*b+a*D b := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

lemma Dadd (a b : S) : D (a+b) = D a+D b := by simp [D, mul_add]
lemma Dsub (a b : S) : D (a-b) = D a-D b := by simp [D, mul_sub]
lemma Dpow (a : S) (n : ℕ) : D (a^n) = n*a^(n-1)*D a := by
  rw [D,D,derivative_pow]
  ring
lemma Dnum (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := by
  change D (n : S) = 0
  simp [D]
lemma Done : D 1 = 0 := by simp [D]
lemma Dexp (f : S) : D (E f) = 2 * E (D f) := by
  ext n
  rw [coeffD, two_mul, map_add]
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp only [E, coeff_expand_mul, coeffD, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp [E, coeff_expand_of_not_dvd 2 (by decide +kernel) _ h]
lemma constE (f : S) : constantCoeff (E f) = constantCoeff f := by
  exact constantCoeff_expand _ _ _
lemma oneE (f : S) : coeff 1 (E f) = 0 :=
  coeff_expand_of_not_dvd 2 _ _ (by decide +kernel)
lemma nz {f : S} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro hf
  simp [hf] at h

lemma fixed {f : S} (h : E f = f) (hc : constantCoeff f = 1) : f = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,hc]
    rw [← h, E, coeff_expand, coeff_one, if_neg hn]
    split
    · next h2 =>
      rw [ih _ (by omega), coeff_one, if_neg (by omega)]
    · rfl

/-- A nonzero solution would have order n with 2n = 1 + n. -/
lemma unique {f s t : S} (h : s*E f = t*f)
    (hs : constantCoeff s ≠ 0) (ht : constantCoeff t = 0) (ht1 : coeff 1 t ≠ 0)
    (h1 : coeff 1 f = 0) : f = 0 := by
  by_contra hn
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (order_finite_iff_ne_zero.mpr hn))
  have hs' : s.order = 0 := by
    apply (order_eq_nat (n := 0)).2
    simp [hs]
  have ht' : t.order = 1 := by
    apply (order_eq_nat (n := 1)).2
    exact ⟨ht1, fun i hi => by rw [show i=0 by omega, coeff_zero_eq_constantCoeff, ht]⟩
  have eq := congrArg order h
  rw [order_mul, order_mul, hs', ht', E, order_expand, ← hm, zero_add, two_smul] at eq
  have he : m+m = 1+m := by exact_mod_cast eq
  have : m = 1 := by omega
  subst m
  exact (order_eq_nat.mp hm.symm).1 h1
end OC
