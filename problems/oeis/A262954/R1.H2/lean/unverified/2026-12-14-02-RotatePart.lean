import SmallRequired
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

theorem divide_support (hg : 0<g) (P : ℕ) :
    ∃ d e, g=d*e ∧ e.Coprime P ∧ ∀ a : ℕ, a.Coprime P → a.Coprime d := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases he : g=1
    · exact ⟨1,1,by omega,by simp,fun a _ => by simp⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd he
    have hm : 0<k := Nat.pos_of_dvd_of_pos (show k∣g by rw [hk];exact dvd_mul_left ..) hg
    have hl : k<g := hk ▸ lt_mul_of_one_lt_left hm hp.one_lt
    obtain ⟨d,e,hde,hc,hd⟩ := ih k hl hm
    by_cases hh : p∣P
    · exact ⟨p*d,e,by rw [hk,hde,mul_assoc],hc,fun a ha =>
        (ha.of_dvd_right hh).mul_right (hd a ha)⟩
    exact ⟨d,p*e,by rw [hk,hde,mul_left_comm],(hp.coprime_iff_not_dvd.mpr hh).mul_left hc,hd⟩

theorem rotate_part (hg : 0<g) (hc : Q.Coprime P) (hr : r^4 ≡ 1 [MOD g*P]) :
    ∃ v : ℕ, v^4 ≡ 1 [MOD g*Q*P] ∧ v ≡ 1 [MOD Q] ∧ v*r ≡ 1 [MOD P] := by
  obtain ⟨d,e,he,hm,hd⟩ := divide_support hg P
  have hh : (e*Q).Coprime (d*P) := (hd _ (hm.mul_left hc)).mul_right (hm.mul_left hc)
  let v := Nat.chineseRemainder hh 1 (r^3)
  have h₁ := v.property.1
  have h₂ := v.property.2
  have ht : d*P ∣ g*P := mul_dvd_mul ⟨e,he⟩ (dvd_refl _)
  have hv : (v:ℕ)*r ≡ 1 [MOD d*P] := by
    apply (h₂.mul_right r).trans
    exact hr.of_dvd ht
  refine ⟨v,?_,h₁.of_dvd (dvd_mul_left ..),hv.of_dvd (dvd_mul_left ..)⟩
  rw [show g*Q*P=e*Q*(d*P) by rw [he];ring,← Nat.modEq_and_modEq_iff_modEq_mul hh]
  refine ⟨by simpa using h₁.pow 4,(h₂.pow 4).trans ?_⟩
  rw [show (r^3)^4=(r^4)^3 by ring]
  simpa using (hr.of_dvd ht).pow 3

theorem lcm_split (_hg : 0<g) (hc : Q.Coprime P) :
    (g*Q).lcm (g*P)=g*Q*P := by
  rw [Nat.lcm_mul_left,hc.lcm_eq_mul,mul_assoc]

end
end A262954.Window

