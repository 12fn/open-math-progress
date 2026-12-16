import TurnShift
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

theorem spacing_mul (hq : 0<q) (_hp : 0<p) : q.gcd p * spacing q p = q.lcm p := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hh := lcm_split hg (Nat.coprime_div_gcd_div_gcd hg)
  rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh
  rw [spacing,← mul_assoc,Nat.mul_div_cancel' h₁,hh]

theorem spacing_pos (hq : 0<q) (hp : 0<p) : 0<spacing q p :=
  Nat.pos_of_mul_pos_left (show 0<q.gcd p * spacing q p by rw [spacing_mul hq hp]; exact Nat.lcm_pos hq hp)

theorem spacing_large (hq : 0<q) (hp : 0<p) (hne : q≠p) : 1<spacing q p := by
  by_contra! hh
  have he := le_antisymm hh (spacing_pos hq hp)
  have ht := spacing_mul hq hp
  rw [he,mul_one] at ht
  have hl := Nat.lcm_pos hq hp
  have h₁ := Nat.le_of_dvd hl (Nat.dvd_lcm_left ..)
  have h₂ := Nat.le_of_dvd hl (Nat.dvd_lcm_right ..)
  have h₃ := Nat.le_of_dvd hq (Nat.gcd_dvd_left q p)
  have h₄ := Nat.le_of_dvd hp (Nat.gcd_dvd_right q p)
  omega

theorem numerator_unit (hq : 0<q) (hp : 0<p) (hb : q.Coprime b)
    (ha : p.Coprime a) (a' : a≤p) :
    (spacing q p).Coprime (joined q b p (p-a)) := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hh := join_split hg (Nat.div_pos (Nat.le_of_dvd hq h₁) hg)
    (Nat.div_pos (Nat.le_of_dvd hp h₂) hg) hc b (p-a)
  rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh
  rw [hh,spacing,Nat.coprime_mul_iff_left,Nat.coprime_add_mul_left_right,
    Nat.coprime_mul_left_add_right]
  exact ⟨hc.mul_right (hb.of_dvd_left (Nat.div_dvd_of_dvd h₁)),hc.symm.mul_right
    ((Nat.coprime_self_sub_right a' |>.mpr ha).of_dvd_left (Nat.div_dvd_of_dvd h₂))⟩

theorem shifted_unit (hq : 0<q) (hp : 0<p) (hb : q.Coprime b)
    (ha : p.Coprime a) (a' : a≤p) (j : ℕ) :
    (spacing q p).Coprime (joined q b p (p-a)+j*spacing q p) :=
  (Nat.coprime_add_mul_right_right ..).mpr (numerator_unit hq hp hb ha a')

end
end A262954.Window

