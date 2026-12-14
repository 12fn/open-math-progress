import TurnStraight
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def postShift (i : ℕ) := X i - a (i+1)
def shortfall (b n j : ℕ) := g j-gapTime b n j

theorem short_add (h : Cycle b n) (hj : j ∈ events b n) :
    gapTime b n j+shortfall b n j=g j :=
  Nat.add_sub_of_le (h.gap_control hj).1

namespace Cycle
variable (h : Cycle b n)
include h

theorem shift_def (hl : b ≤ i) (hn : i < n) :
    postShift i + a (i+1)=X i := by
  have := h.decrease (by omega : b < b+1) (show b+1 ≤ i+1 by omega) hn
  have := reset h.pos h.start
  apply Nat.sub_add_cancel
  unfold X at *;omega

theorem shift_scale (hl : b ≤ i) (hn : i < n) :
    postShift i=11*(i-b)+drift (b+1) (i+1) ∧
    jumpLevel i+5*drift (b+1) (i+1)=6*X b+5*(i-b) := by
  have ha := h.shift_candidate (i:=b+1) (by omega) (show b+1 ≤ i+1 by omega) hn
  have := h.shift_def hl hn
  rw [C,C,reset h.pos h.start] at ha
  unfold jumpLevel X at *
  omega

theorem shift_step (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    postShift j+1=postShift i+11*gapTime b n j+g j ∧
    jumpLevel j + 5*shortfall b n j=jumpLevel i+5 ∧
    C j+10*postShift i=11*X i+10 := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hh : b≤prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [hs] at hh
  have := h.shift_def hh.1 (hh.2.trans hn)
  have := h.shift_def hl.le hn
  have := h.advance hl hn
  have := short_add h hj
  have hc := (h.previous_candidate hl hn.le).2
  rw [hs] at hc
  have ht : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [hs]
  unfold C jumpLevel X at *;omega

theorem shift_divisor (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    postShift i ≡ 1+11*shortfall b n j [MOD g j] := by
  have he := (h.shift_step hj hs).1
  have hv := short_add h hj
  have hd := h.shift_def (mem_events.mp hj).1.1.le (mem_events.mp hj).1.2
  have ht := Nat.dvd_sub (size_X j) (Nat.dvd_sub
    (show g j ∣ a j from Nat.gcd_dvd_left _ _) (dvd_refl _))
  have := h.advance (mem_events.mp hj).1.1 (mem_events.mp hj).1.2
  rw [show X j-(a j-g j)=postShift j by omega] at ht
  have hp : g j ∣ 12*g j := dvd_mul_left _ _
  have hu : postShift j+(1+11*shortfall b n j)=postShift i+12*g j := by omega
  apply Eq.symm
  calc
    (1+11*shortfall b n j)%g j = (postShift j+(1+11*shortfall b n j))%g j := by
      simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd ht]
    _ = postShift i%g j := by rw [hu];simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd hp]



theorem short_size (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    g j ≤ max (postShift i) (11*shortfall b n j+11) := by
  have hv := h.shift_divisor hj hs
  rcases lt_trichotomy (postShift i) (1+11*shortfall b n j) with hl|he|hl
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hv)
    omega
  · have hc := (h.shift_step hj hs).2.2
    have hd : 11 ∣ C j := by omega
    obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
    have := h.gap_window hl hn.le 11 (by decide) hd
    have := short_add h hj
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hv.symm)
  omega

theorem reset_clean (hp : (X b).Prime) (hj : j ∈ events b n) :
    (g j).Coprime (j-b) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have ha := h.advance hl hn
  have := h.decrease (i:=b+1) (by omega) hl hn.le
  have := reset h.pos h.start
  have hv : ¬ X b ∣ g j := by
    intro hd
    have hh := Nat.le_of_dvd (g_positive j) hd
    have he : j=b+1 := by omega
    subst j
    have hco := x_coprime b
    have := size_X (b+1)
    have hx := hd.trans this
    have ht : X b ∣ 10 := by
      have hv := Nat.dvd_sub hx (dvd_refl (X b))
      rwa [show X (b+1)-X b=10 by unfold X;omega] at hv
    exact hp.ne_one (hco.eq_one_of_dvd ht)
  have hc := (hp.coprime_iff_not_dvd.mpr hv).symm
  exact Nat.coprime_iff_gcd_eq_one.mpr (hc.eq_one_of_dvd_left (Nat.gcd_dvd_left _ _)
    ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (g j) (j-b)) 10)).mpr
      (by rw [show X b+10*(j-b)=X j by unfold X;omega]
          exact (Nat.gcd_dvd_left _ _).trans (size_X _))))

end Cycle
end ZeroSpacing
#check Nat.Coprime.eq_one_of_dvd
#check Nat.Coprime.eq_one_of_dvd_left
#check Nat.eq_one_of_dvd_coprimes
