import Mwide
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def Spaced (R k : ℕ) := ∀ d : ℕ, d ∣ k → divWidth R < |Real.log d - 1/2 * Real.log k|

lemma spaced_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → Spaced R k :=
  separated_regular (by norm_num) (by norm_num)

lemma spaced_upper {R k p u v : ℕ} (hp : 0 < p) (hl : p < k) (hh : k < 2*p)
    (hu : k = u*v) (hs : Spaced R k)
    (hg : (Real.log p + 1)/2 ≤ Real.log u + divWidth R) : v ≤ u := by
  have hk : 0 < k := by omega
  have hu' : u ∣ k := hu ▸ dvd_mul_right u v
  have h0 := Nat.pos_of_dvd_of_pos hu' hk
  have h1 := Nat.pos_of_dvd_of_pos (show v ∣ k from hu ▸ dvd_mul_left _ _) hk
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr hh.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at hlog
  have hx : Real.log k = Real.log u + Real.log v := by
    rw [hu,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hw := hs _ hu'
  rw [← Nat.cast_le (α:=ℝ),← Real.log_le_log_iff (by positivity) (by positivity)]
  have he : 0 < divWidth R := Real.exp_pos _
  rcases lt_abs.mp hw with h|h <;> linarith [Real.log_two_lt_d9]

lemma gcd_small {R p k l : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) (hs : Spaced R k)
    (hl : l < p^2) (hf : l - carmichael l = p) (ht : Spaced R l)
    (hne : k ≠ l) :
    Real.log (k.gcd l) + divWidth R < (Real.log p + 1)/2 := by
  obtain ⟨hpk,ho,hk',hn⟩ := witness_shape hp h2.ne' hk he
  obtain ⟨hpl,ho',hl',hn'⟩ := witness_shape hp h2.ne' hl hf
  have h₁ := two_lam_lt (by omega) ho hk' hn
  have h₂ := two_lam_lt (by omega) ho' hl' hn'
  let g := k.gcd l
  have hkg : g ∣ k := Nat.gcd_dvd_left _ _
  have hlg : g ∣ l := Nat.gcd_dvd_right _ _
  by_contra! h
  have hb := spaced_upper hp.pos hpk (by omega) (Nat.mul_div_cancel' hkg).symm hs h
  have hc := spaced_upper hp.pos hpl (by omega) (Nat.mul_div_cancel' hlg).symm ht h
  have ha : 1 < k/g ∧ 1 < l/g := by
    have ha := Nat.mul_div_cancel' hkg
    have hd := Nat.mul_div_cancel' hlg
    have ha' := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hkg) (by omega)
    have hd' := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hlg) (by omega)
    constructor
    · by_contra! h'
      rw [show k/g = 1 by omega,mul_one] at ha
      have := Nat.mul_le_mul_left g (show 2 ≤ l/g by by_contra! hh; rw [show l/g = 1 by omega,mul_one] at hd; omega)
      omega
    · by_contra! h'
      rw [show l/g = 1 by omega,mul_one] at hd
      have := Nat.mul_le_mul_left g (show 2 ≤ k/g by by_contra! hh; rw [show k/g = 1 by omega,mul_one] at ha; omega)
      omega
  have hu := unique_large_factor hp h2 ha.1 hb (by rwa [Nat.mul_div_cancel' hkg])
    (by rwa [Nat.mul_div_cancel' hkg]) ha.2 hc (by rwa [Nat.mul_div_cancel' hlg])
    (by rwa [Nat.mul_div_cancel' hlg])
  exact hne ((Nat.mul_div_cancel' hkg).symm.trans
    ((congrArg (g * ·) hu).trans (Nat.mul_div_cancel' hlg)))
#print axioms gcd_small
end OMA.A277312
