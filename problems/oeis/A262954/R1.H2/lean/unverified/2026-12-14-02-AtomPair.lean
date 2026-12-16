import Deletion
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

theorem psi_product (hq : 0<q) (hp : 0<p) (a b x : ℕ) :
    psi (q*p) ((b*p+a*q)*x) = psi q (b*(x%q))*psi p (a*(x%p)) := by
  rw [psi_eq hq (show b*(x%q) ≡ b*x [MOD q] from
    (show x%q≡x [MOD q] from Nat.mod_mod ..).mul_left b),
    psi_eq hp (show a*(x%p) ≡ a*x [MOD p] from
    (show x%p≡x [MOD p] from Nat.mod_mod ..).mul_left a),
    add_mul,psi_add,show b*p*x=p*(b*x) by ring,show a*q*x=q*(a*x) by ring,
    psi_cancel hq]
  conv => lhs; lhs; rw [mul_comm q p,psi_cancel hp]

theorem rootAmp_mul (hq : 0<q) (hp : 0<p) (hc : q.Coprime p) (n a b : ℕ) :
    rootAmp n q b * rootAmp n p a = rootAmp n (q*p) (b*p+a*q) := by
  rw [rootAmp,rootAmp,rootAmp,rootAvg,rootAvg,rootAvg,div_mul_div_comm,
    blocked_mul hq hp hc,Nat.cast_mul,sum_mul_sum]
  apply congrArg (· / (((blocked n q).card:ℂ) * (blocked n p).card))
  rw [← RedLog.block_crt hq hp hc n (fun x y => conj (psi q (b*x)) * conj (psi p (a*y)))]
  exact sum_congr rfl fun x _ => by rw [psi_product hq hp,map_mul]

theorem rootAmp_conj (hp : 0<p) (ha : a≤p) (n : ℕ) :
    conj (rootAmp n p a) = rootAmp n p (p-a) := by
  rw [rootAmp,rootAmp,rootAvg,rootAvg,map_div₀,map_natCast,map_sum]
  apply congrArg (· / ((blocked n p).card:ℂ))
  refine sum_congr rfl fun x _ => ?_
  have he : psi p ((p-a)*x)*psi p (a*x)=1 := by
    rw [← psi_add,← add_mul,Nat.sub_add_cancel ha,psi_eq hp
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p x)),psi_zero]
  apply congrArg conj
  rw [← mul_one (conj _),← he,mul_left_comm]
  have h₁ : conj (psi p (a*x))*psi p (a*x)=1 := by
    rw [mul_comm,psi,← Wave.e_neg,← Wave.e_add,add_neg_cancel,Wave.e_zero]
  rw [h₁,mul_one]

theorem rootAmp_pair (hq : 0<q) (hp : 0<p) (hc : q.Coprime p) (ha : a≤p) (n b : ℕ) :
    rootAmp n q b * conj (rootAmp n p a) = rootAmp n (q*p) (b*p+(p-a)*q) := by
  rw [rootAmp_conj hp ha,rootAmp_mul hq hp hc]

end
end A262954.Window
