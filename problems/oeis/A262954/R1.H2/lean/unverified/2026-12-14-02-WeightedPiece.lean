import GcdPrice
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem local_ratio (hq : 0<q) (hg : 0<g) (ht : 0<T) (hl : g≤D)
    (hd : g∣8*n+1) (ho : e%2=1) (hc : e.Coprime (8*n+1))
    (he : e=q/(q.gcd g)*T) :
    q*(((blocked n (g*e)).card:ℝ)/↑(g*e:ℕ))*LogBound.tau (q.gcd g)^3 ≤
      taxed n D q g * (LogBound.tau q^3*(LogBound.tau T^2/T)) := by
  let l := q.gcd g
  let v := q/l
  have hv : v∣q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have h₀ := Nat.pos_of_dvd_of_pos hv hq
  have h₁ : l*v=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have he' : e=v*T := he
  have hv' : v∣e := ⟨T,he'⟩
  have hl' : l∣8*n+1 := dvd_trans (Nat.gcd_dvd_right ..) hd
  have hp : 0<e := he'.symm ▸ Nat.mul_pos h₀ ht
  have h₂ : ((blocked n e).card:ℝ) ≤ LogBound.tau v^3*LogBound.tau T^2 := by
    have hh : ((blocked n e).card:ℝ) ≤ LogBound.tau e^2 := by
      unfold LogBound.tau;exact_mod_cast clean_roots ho hc
    apply hh.trans
    rw [he']
    apply (pow_le_pow_left₀ (tau_pos _) (tau_prod v T) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (tau_min h₀) (by decide)) (sq_nonneg _)
  have he₃ : LogBound.tau q=LogBound.tau l*LogBound.tau v := by
    conv => lhs; rw [← h₁]
    exact tau_coprime (Nat.Coprime.of_dvd hv' hl' hc).symm
  rw [taxed,if_pos hl,he₃,blocked_mul hg hp (hc.of_dvd_right hd).symm,Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
      (by positivity)) (Nat.cast_nonneg _)) (pow_nonneg (tau_pos _) _)).trans
  have hh : (q:ℝ)*T=l*(e:ℝ) := by
    exact_mod_cast (show q*T=l*e by rw [he',← mul_assoc,h₁])
  change _ ≤ ((l:ℝ)*_/_)*_
  apply le_of_eq
  field_simp
  unfold l at *
  linear_combination ((blocked n g).card:ℝ) * LogBound.tau v^3 * LogBound.tau T^2 *
    LogBound.tau (q.gcd g)^3 * hh

end
end A262954.Window
