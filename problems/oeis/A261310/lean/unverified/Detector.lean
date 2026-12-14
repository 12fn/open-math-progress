import RateQuot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def detector (b n s t j : ℕ) := Nat.gcd (rateLevel s t (prevJump b n j)) (C j)

theorem candidate_clean (j : ℕ) : (C j).Coprime 10 := by
  rw [C,Nat.coprime_add_mul_left_left]
  exact x_coprime _

theorem detect_right (b n s t j : ℕ) : detector b n s t j ∣ C j :=
  Nat.gcd_dvd_right _ _

theorem windowBound.forbid (hw : windowBound j d) (hq : 1 < q) (hd : q ∣ C j)
    (hu : 0 < u) (hl : u < d) : ¬q ∣ a j + u := by
  have := hw q hq hd
  intro hv
  have hh := Nat.dvd_sub hv (dvd_mul_right q (a j/q))
  have he := Nat.div_add_mod (a j) q
  rw [show a j+u-q*(a j/q)=a j%q+u by omega] at hh
  have := Nat.le_of_dvd (by omega) hh
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_identity (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j)+10*(s*a j+t*g j) = (s+t)*C j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [h.rate_move hj hr,rateLevel,C]
  linarith only [congrArg (t * ·) (h.advance hl hn)]

theorem detect_left (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    g j ∣ detector b n s t j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [detector,h.rate_move hj hr]
  exact Nat.dvd_gcd (h.rate_dvd hl.le hn) (jump_coords.mp (dvd_refl _)).2

theorem detect_value (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    detector b n s t j ∣ s*a j+t*g j := by
  have hf := (candidate_clean j).of_dvd_left (detect_right b n s t j)
  apply hf.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right (show detector b n s t j ∣ rateLevel s t (prevJump b n j)
    from Nat.gcd_dvd_left _ _)).mpr
  rw [h.rate_identity hj hr]
  exact dvd_mul_of_dvd_right (detect_right _ _ _ _ _) _


theorem detect_coprime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hc : s.Coprime t) : s.Coprime (detector b n s t j) := by
  have hh : s*gapTime b n j + t = t*g j := by
    rw [show s*gapTime b n j = t*(g j-1) from hr,←Nat.mul_succ]
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (g_positive j)] 
  apply Nat.coprime_of_dvd
  intro p hp hd he
  have hv := he.trans (h.detect_value hj hr)
  have ht := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd (a j))).mpr hv
  rw [←hh] at ht
  exact hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd
    ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd _)).mpr ht))

end Cycle
end ZeroSpacing
