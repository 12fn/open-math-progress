import GoUp
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

variable {k l m : ℕ}

theorem six_congr {P : ℕ} (h20 : P%20=9) (h3 : P%3=1) (h23 : 23 ∣ P+250)
    (h311 : 311 ∣ P+3370) (h811 : 811 ∣ P+11490) :
    P%348064980=225275389 := by
  have combine {t d : ℕ} (h : d ∣ P+t) (h' : d ∣ 225275389+t) :
      P ≡ 225275389 [MOD d] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) ((Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr h').symm)
  change P ≡ 225275389 [MOD 429180*811]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 429180 811)).mp
  refine ⟨?_,combine h811 (by decide)⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1380 311)).mp
  refine ⟨?_,combine h311 (by decide)⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 60 23)).mp
  refine ⟨?_,combine h23 (by decide)⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 20 3)).mp ⟨h20,h3⟩

namespace Cycle
variable (h : Cycle b n)
include h

set_option maxRecDepth 8192 in
theorem lift_six (hp : (X b).Prime)
    (h1 : LiftStep b n b i) (h2 : LiftStep b n i j) (h3 : LiftStep b n j k)
    (h4 : LiftStep b n k l) (h5 : LiftStep b n l m) (h6 : LiftStep b n m r) :
    i=b+2 ∧ j=b+25 ∧ k=b+26 ∧ l=b+337 ∧ m=b+338 ∧ r=b+1149 ∧
    g i=3 ∧ g j=23 ∧ g k=3 ∧ g l=311 ∧ g m=3 ∧ g r=811 ∧
    jumpLevel r=6*X b+5 ∧ X b%348064980=225275389 := by
  obtain ⟨a1,b1,c1,hp'⟩ := h.lifting_start h1
  obtain ⟨a2,b2,c2⟩ := h.lift_known hp h2 h1.jump c1 a1 (q:=23) (by decide) (by decide)
  obtain ⟨a3,b3,c3⟩ := h.lift_back h3 h2.jump c2 a2 (by decide) hp'
  obtain ⟨a4,b4,c4⟩ := h.lift_known hp h4 h3.jump c3 a3 (q:=311) (by decide) (by decide)
  obtain ⟨a5,b5,c5⟩ := h.lift_back h5 h4.jump c4 a4 (by decide) hp'
  obtain ⟨a6,b6,c6⟩ := h.lift_known hp h6 h5.jump c5 a5 (q:=811) (by decide) (by decide)
  refine ⟨a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6,c6,?_⟩
  have hb := value_parity h.pos
  rw [h.start] at hb
  have hh := size_X j
  have ht := size_X l
  have hu := size_X r
  rw [b2,a2] at hh
  rw [b4,a4] at ht
  rw [b6,a6] at hu
  refine six_congr ?_ hp' ?_ ?_ ?_
  · unfold X;omega
  · rw [show X b+250=X (b+(2+23)) by unfold X;omega];exact hh
  · rw [show X b+3370=X (b+337) by unfold X;omega];exact ht
  · rw [show X b+11490=X (b+1149) by unfold X;omega];exact hu

end Cycle
end ZeroSpacing



