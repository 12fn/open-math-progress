import RateTrim
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rate_upper_two {A B D n : ℕ} (ha : 0 < A) (hl : 3*A ≤ 2*B)
    (hd : 0 < D) (hn : n ≤ B*D) :
    n.choose (A*D-1) * rateDen A B ^ D ≤ 2*rateNum B ^ D := by
  have hl' : 3*(A*D) ≤ 2*(B*D) := by nlinarith
  have h := choose_prev_upper (by positivity : 0 < A*D) (by omega : A*D ≤ B*D)
    (by omega : A*D ≤ 2*(B*D-A*D+1))
  have hh := (Nat.choose_le_choose _ hn).trans h
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (rate_bin ha (by omega : A<B)).1

def rateFive (A B U V : ℕ) : Prop :=
  480*(B*64+1)*(U*rateDen A B)^64 < (rateNum B*V)^64 ∧
    65*(U*rateDen A B) ≤ 64*(rateNum B*V)

instance (A B U V : ℕ) : Decidable (rateFive A B U V) := by unfold rateFive;infer_instance

lemma rate_five {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A ≤ B) (hu : B ≤ 6*A)
    (hd : 64 ≤ D) (hb : b ≤ 3) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : rateFive A B U V) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<64) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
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

