import ReducedTwo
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

theorem phase_ortho (hd : 0<d) (hp : p.Prime) (hb : ¬p∣b) (x : ℕ) :
    ∑ j ∈ range p, conj (psi (d*p) (b*(x+d*j))) = 0 := by
  rw [← map_sum]
  have he (j) : psi (d*p) (b*(x+d*j)) = psi (d*p) (b*x)*psi p (j*b) := by
    rw [mul_add,show b*(d*j)=d*(j*b) by ring,psi_add,psi_cancel hd]
  simp_rw [he,← mul_sum,psi_ortho hp.pos,if_neg hb,mul_zero,map_zero]

theorem phase_silent (hw : shallow n X) (hq : 0<d*p) (hl : d*p≤X)
    (hp : p.Prime) (hd : p∣d) (hm : p∣8*n+1) (hb : ¬p∣b) : rootAmp n (d*p) b=0 := by
  have h₂ : p≠2 := by rintro rfl;omega
  rw [rootAmp,rootAvg,blocked,sum_filter,Wide.periods]
  suffices h : ∀ x : ℕ, (∑ j ∈ range p,
      if 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] then conj (psi (d*p) (b*(x+d*j))) else 0) = 0 by
    rw [sum_eq_zero (fun x _ => h x),zero_div]
  intro x
  by_cases hx : 8*x^4 ≡ 8*n+1 [MOD d]
  · have he (j) : 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] ↔ 8*x^4 ≡ 8*n+1 [MOD d*p] := by
      have ht := Wide.root_congr hw hl hp h₂ hd hm
        ((((Wave.digit_mod x d j).pow 4).mul_left 8).trans hx) hx
      exact ⟨ht.symm.trans,ht.trans⟩
    simp_rw [he]
    split_ifs
    · exact phase_ortho (Nat.pos_of_mul_pos_right hq) hp hb x
    simp
  exact sum_eq_zero fun j _ => if_neg fun hj =>
    hx (((((Wave.digit_mod x d j).pow 4).mul_left 8).symm).trans (hj.of_dvd (dvd_mul_right ..)))

theorem active_squarefree (hw : shallow n X) (hq : 0<q) (hl : q≤X)
    (hb : q.Coprime b) (ha : rootAmp n q b≠0) : Squarefree (q.gcd (8*n+1)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hr := h.trans (Nat.gcd_dvd_left ..)
  have hm := (dvd_mul_right p p).trans (h.trans (Nat.gcd_dvd_right ..))
  have hd := (dvd_mul_left p p).trans hr
  obtain ⟨d,he⟩ := hd
  rw [mul_comm] at he
  have he' : p∣d := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [mul_comm p d,← he])
  have hn : ¬p∣b := fun h => hp.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd ((dvd_mul_left p p).trans hr) h)
  rw [he] at hq hl ha
  exact ha (phase_silent hw hq hl hp he' hm hn)

end
end A262954.Window
