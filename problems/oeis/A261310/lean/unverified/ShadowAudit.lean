import Rates
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def drift (i j : ℕ) := ∑ t ∈ Ico i j, (g t-1)

theorem jump_coords {i p : ℕ} : p ∣ g i ↔ p ∣ X i ∧ p ∣ C i := by
  constructor
  · intro hh
    have hx := hh.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _)
    have ha := hh.trans (show g i ∣ a i from Nat.gcd_dvd_left _ _)
    exact ⟨hx,dvd_add hx (dvd_mul_of_dvd_right ha _)⟩
  · rintro ⟨hx,hc⟩
    have hcop : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
    exact Nat.dvd_gcd ((hcop.of_dvd_left hx).dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right hx).mpr hc)) hx

namespace Cycle
variable {b n i j p : ℕ} (h : Cycle b n)
include h

theorem shift_candidate (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) :
    C i = C j+10*drift i j := by
  induction j,hij using Nat.le_induction with
  | base => simp [drift]
  | succ j hij ih =>
    specialize ih (by omega)
    have := h.advance (hi.trans_le hij) hj
    have := h.pos_g (hi.trans_le hij) hj
    rw [drift,sum_Ico_succ_top hij]
    unfold C X drift at ih
    unfold C X
    omega

theorem from_left (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) (hp : p ∣ g i) :
    p ∣ g j ↔ p ∣ j-i ∧ p ∣ drift i j := by
  obtain ⟨hx,hc⟩ := jump_coords.mp hp
  have hcop : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hc' := hcop.of_dvd_left hx
  rw [h.shift_candidate hi hij hj] at hc
  rw [jump_coords,show X j = X i + 10*(j-i) by unfold X; omega,← Nat.dvd_add_iff_right hx]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨hc'.dvd_of_dvd_mul_left h1,hc'.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right h2).mpr hc)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨dvd_mul_of_dvd_right h1 _,(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h2 10)).mpr hc⟩

theorem from_right (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) (hp : p ∣ g j) :
    p ∣ g i ↔ p ∣ j-i ∧ p ∣ drift i j := by
  obtain ⟨hx,hc⟩ := jump_coords.mp hp
  rw [show X j = X i + 10*(j-i) by unfold X; omega] at hx
  rw [jump_coords,h.shift_candidate hi hij hj,← Nat.dvd_add_iff_right hc]
  constructor
  · rintro ⟨h1,h2⟩
    exact (h.from_left hi hij hj (jump_coords.mpr ⟨h1,by
      rw [h.shift_candidate hi hij hj]; exact dvd_add hc h2⟩)).mp hp
  · rintro ⟨h1,h2⟩
    exact ⟨(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h1 10)).mpr hx,dvd_mul_of_dvd_right h2 _⟩

end Cycle
end ZeroSpacing
#print axioms ZeroSpacing.jump_coords
#print axioms ZeroSpacing.Cycle.shift_candidate
#print axioms ZeroSpacing.Cycle.from_left
#print axioms ZeroSpacing.Cycle.from_right
