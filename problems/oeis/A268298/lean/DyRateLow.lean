import RateTrim6
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rate_lower_five {D p : ℕ} (hd : 64 ≤ D) (he : p+1=5*D) :
    5*(48*D).choose (p-1)<(6*p).choose (8*D-1) ∧
    5*(4*p).choose (12*D-1)<(6*p).choose (8*D-1) ∧
    5*(8*p).choose (6*D-1)<(6*p).choose (8*D-1) := by
  rw [show 6*p=30*D-6 by omega]
  have hh := fun {U V x : ℕ} => rate_five6 (U:=U) (V:=V) (x:=x) (by decide : 0<8) (by decide : 2*8 < 30) (by decide) hd (le_refl 6)
  have h1 := rate_upper_two (by decide : 0<5) (by decide) (by omega : 0<D)
    (le_refl (48*D))
  have h2 : (48*D).choose (p-1) ≤ (48*D).choose (5*D-1) := by
    rw [show 5*D-1=p by omega]
    have h := choose_prev_upper (by omega : 0<p) (by omega : p≤48*D) (by omega : p≤1*(48*D-p+1))
    simpa using h
  refine ⟨hh (rate_den_pos (by decide) (by decide)) ((Nat.mul_le_mul_right _ h2).trans h1)
    (by decide +kernel),?_,?_⟩
  · exact hh (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<12) (by decide) (by omega) (by omega : 4*p≤20*D))
      (by decide +kernel)
  · exact hh (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<6) (by decide) (by omega) (by omega : 8*p≤40*D))
      (by decide +kernel)

