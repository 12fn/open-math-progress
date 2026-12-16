import UnitTurn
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
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem join_split (hg : 0<g) (hq : 0<Q) (hp : 0<P) (hc : Q.Coprime P)
    (b a : ℕ) : joined (g*Q) b (g*P) a = P*b+Q*a := by
  rw [joined,lcm_split hg hc,Nat.mul_div_cancel_left _ (Nat.mul_pos hg hq),
    mul_right_comm g Q P,Nat.mul_div_cancel_left _ (Nat.mul_pos hg hp)]

theorem turn_congr (hv : x ≡ 1 [MOD Q]) (hr : x*r ≡ 1 [MOD P]) (b a : ℕ) :
    x*(P*b+Q*(a*r)) ≡ P*b+Q*a [MOD Q*P] := by
  have h₁ := (hv.mul_right b).mul_right' P
  have h₂ := (hr.mul_right a).mul_left' Q
  rw [one_mul,mul_comm b P] at h₁
  rw [one_mul] at h₂
  convert h₁.add h₂ using 1
  ring

theorem turn_shift (hg : 0<g) (hq : 0<Q) (hp : 0<P) (hc : Q.Coprime P)
    (hr : r^4 ≡ 1 [MOD g*P]) (n b a : ℕ) :
    ∃ j<g, rootAmp n ((g*Q).lcm (g*P)) (joined (g*Q) b (g*P) (a*r)) =
      rootAmp n ((g*Q).lcm (g*P)) (joined (g*Q) b (g*P) a+j*(Q*P)) := by
  obtain ⟨v,hv,h₁,h₂⟩ := rotate_part hg hc hr
  obtain ⟨j,hj,he⟩ := shift_mod hg (Nat.mul_pos hq hp) (turn_congr h₁ h₂ b a)
  rw [← mul_assoc g Q P] at he
  refine ⟨j,hj,?_⟩
  rw [join_split hg hq hp hc,join_split hg hq hp hc,lcm_split hg hc,
    ← turn_amp (by positivity) hv n (P*b+Q*(a*r))]
  exact amp_mod (by positivity) he n

def spacing (q p : ℕ) := q/q.gcd p*(p/q.gcd p)

theorem shift_exists (hq : 0<q) (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n b a : ℕ) :
    ∃ j<q.gcd p, rootAmp n (q.lcm p) (joined q b p (a*r)) =
      rootAmp n (q.lcm p) (joined q b p a+j*spacing q p) := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hh := turn_shift hg (Nat.div_pos (Nat.le_of_dvd hq h₁) hg)
    (Nat.div_pos (Nat.le_of_dvd hp h₂) hg) hc (r:=r) (by rwa [Nat.mul_div_cancel' h₂]) n b a
  rwa [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh

end
end A262954.Window

