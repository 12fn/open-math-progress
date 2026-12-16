import DyadStrict
open Finset OMA.S_oeis_a268298
namespace A268298

lemma penultimate {a v : ℕ} (hv : 27 ≤ v) (hl : a < v) (hu : v < 2*a) :
    G (4*v) (2*a) + G (2*v) (4*a) < 0 := by
  have h := middle_gap (by omega : 5 ≤ 2*a) (by omega : 2*a < 2*v) (by omega)
  unfold U at h
  rw [show 2*(2*a)=4*a by omega,show 2*(2*v)=4*v by omega] at h
  rw [G_F (by omega) (by omega), F_two _ (by omega), G_swap (2*v),
    G_F (by omega) (by omega), F_two _ (by omega)]
  omega

lemma last_three {a v : ℕ} (hv : v=27 ∨ 81 ≤ v) (ha : Even a) (hl : a < 2*v)
    (hu : v < 2*a) (hne : a ≠ v) :
    G (8*v) a + G (4*v) (2*a) + G (2*v) (4*a) < 0 := by
  have hv' : 27 ≤ v := by omega
  rcases lt_or_gt_of_ne hne with h|h
  · have hi := penultimate hv' h hu
    obtain ⟨z,hz⟩ := ha
    rw [← two_mul] at hz; subst a
    have hj := even_neg (by omega : 1 < 8*v) (by omega : 0 < z) (.inr (by omega))
    omega
  have hi : H (2*v) a < H a (2*v) := by
    rcases hv with rfl|hv
    · exact H_twentyseven h hl
    · exact H_strict (by omega) hl (by omega)
  have hj := even_neg (by omega : 1 < 4*v) (by omega : 0 < a) (.inr (by omega))
  unfold H at hi
  rw [show 4*(2*v)=8*v by omega] at hi
  rw [G_F (by omega) (by omega),G_swap (2*v),
    G_F (d := 4*a) (by omega) (by omega), F_two _ (by omega)]
  obtain ⟨z,hz⟩ := ha
  rw [← two_mul] at hz; subst a
  rw [F_two _ (by omega)]
  omega
