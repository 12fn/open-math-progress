import OddDigits
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rate_five_late {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A ≤ B) (hu : B ≤ 6*A)
    (hd : 128 ≤ D) (hb : b ≤ 3) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : 480*(B*128+1)*(U*rateDen A B)^128 < (rateNum B*V)^128 ∧
    129*(U*rateDen A B) ≤ 128*(rateNum B*V)) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<128) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
  have h2 := rate_trim ha hl hu (by omega : 2≤D) hb
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (B*D+1)*48*(V^D*rateDen A B^D))).mp
  calc
    _ = 5*(B*D+1)*48*(x*V^D)*rateDen A B^D := by ring
    _ ≤ 5*(B*D+1)*48*(2*U^D)*rateDen A B^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 480*(B*D+1)*(U*rateDen A B)^D := by rw [mul_pow];ring
    _ < (rateNum B*V)^D := h
    _ = rateNum B ^ D * V^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

lemma rate_seven {D p : ℕ} (hD : 64 ≤ D) (hp : p+1=7*D) :
    5*(12*D).choose (p-1) < (3*p).choose (4*D-1) ∧
    5*(2*p).choose (6*D-1) < (3*p).choose (4*D-1) ∧
    5*(4*p).choose (3*D-1) < (3*p).choose (4*D-1) := by
  have ha : 0 < 4 := by decide
  have hb : 2*4 ≤ 3*7 := by omega
  have hu : 3*7 ≤ 6*4 := by omega
  have hh : 3*p=3*7*D-3 := by rw [mul_assoc,← hp];omega
  have hf : 2*p ≤ (2*7)*D := by rw [mul_assoc,← hp];omega
  have hg : 4*p ≤ (4*7)*D := by rw [mul_assoc,← hp];omega
  rw [hh]
  refine ⟨rate_five ha hb hu hD le_rfl (by decide) (rate_twelve _ _) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<6) (by omega) (by omega) hf) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<3) (by omega) (by omega) hg) ?_⟩ <;>
    decide +kernel


lemma rate_nine_ten {D p : ℕ} (hD : 128 ≤ D) (hp : p+1=9*D ∨ p+1=10*D) :
    5*(3*p).choose (4*D-1) < (2*p).choose (6*D-1) := by
  rcases hp with h|h
  · rw [show 2*p=18*D-2 by omega]
    exact rate_five_late (by decide) (by decide) (by decide) hD (by decide)
      (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<4) (by decide) (by omega)
        (by omega : 3*p ≤ 27*D)) (by decide +kernel)
  rw [show 2*p=20*D-2 by omega]
  exact rate_five (by decide) (by decide) (by decide) (by omega : 64 ≤ D) (by decide)
    (rate_den_pos (by decide) (by decide))
    (rate_upper_two (by decide : 0<4) (by decide) (by omega)
      (by omega : 3*p ≤ 30*D)) (by decide +kernel)
