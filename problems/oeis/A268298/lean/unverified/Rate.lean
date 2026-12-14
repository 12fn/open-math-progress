import ChainNear
open Finset OMA.S_oeis_a268298
namespace A268298

def rateNum (B : ℕ) := B^B

def rateDen (A B : ℕ) := A^A*(B-A)^(B-A)

lemma rate_num_pos {B : ℕ} (hb : 0 < B) : 0 < rateNum B := by
  unfold rateNum
  positivity

lemma rate_den_pos {A B : ℕ} (ha : 0 < A) (hb : A < B) : 0 < rateDen A B := by
  have : 0 < B-A := by omega
  unfold rateDen
  positivity

lemma rate_bin {A B D : ℕ} (ha : 0 < A) (hb : A < B) :
    (B*D).choose (A*D) * rateDen A B ^ D ≤ rateNum B ^ D ∧
    rateNum B ^ D ≤ (B*D+1) * ((B*D).choose (A*D) * rateDen A B ^ D) := by
  have he : A+(B-A) = B := by omega
  have hh : A*D ≤ B*D := Nat.mul_le_mul_right D hb.le
  have hu := wt_upper A (B-A) hh
  have hl := wt_lower ha (by omega : 0 < B-A) hh
    (by rw [← Nat.sub_mul];nlinarith) (by rw [← Nat.sub_mul];nlinarith)
  rw [he,← Nat.sub_mul,mul_assoc] at hu hl
  unfold rateNum rateDen
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  exact ⟨hu,hl⟩
#print axioms rate_bin

def scaledC (A B D : ℕ) := (B*D).choose (A*D-1)

lemma rate_prev {A B D Q : ℕ} (ha : 0 < A) (hb : A < B) (hd : 0 < D) (hq : B ≤ Q) :
    scaledC A B D * rateDen A B ^ D ≤ Q * rateNum B ^ D ∧
    rateNum B ^ D ≤ (Q*D+1) * Q * (scaledC A B D * rateDen A B ^ D) := by
  have hl : D ≤ A*D := Nat.le_mul_of_pos_left D ha
  have hu := Nat.mul_le_mul_right D hq
  have hs := Nat.mul_le_mul_right D (show A+1 ≤ B by omega)
  rw [add_mul,one_mul] at hs
  have hx : 0 < A*D := by positivity
  have h1 := choose_prev_upper hx (by omega : A*D ≤ B*D)
    (show A*D ≤ Q*(B*D-A*D+1) by have := Nat.mul_le_mul_left Q (by omega : D ≤ B*D-A*D+1);omega)
  have h2 := choose_prev_lower hx (by omega : A*D ≤ B*D)
    (show B*D-A*D+1 ≤ Q*(A*D) by have := Nat.mul_le_mul_left Q hl;omega)
  obtain ⟨h3,h4⟩ := rate_bin (D:=D) ha hb
  constructor
  · apply (Nat.mul_le_mul_right _ h1).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  apply h4.trans
  rw [mul_assoc (Q*D+1),← mul_assoc Q]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2)

lemma rate_bound {A B Q : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q) :
    rateNum B ≤ Q^Q ∧ rateDen A B ≤ (Q^Q)^2 := by
  have h (a : ℕ) (hh : a ≤ Q) : a^a ≤ Q^Q :=
    (Nat.pow_le_pow_left hh a).trans (Nat.pow_le_pow_right (by omega) hh)
  exact ⟨h B hq,by rw [rateDen,sq];exact Nat.mul_le_mul (h A (by omega)) (h _ (by omega))⟩

#print axioms rate_prev
