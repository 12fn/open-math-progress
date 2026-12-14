import EndBounds
open Finset OMA.S_oeis_a268298
namespace A268298

lemma H_strict_step {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2*a)
    (h' : H b a ≤ H a b) : H (b+1) a < H a (b+1) := by
  have h := binom_iter_lo (n := 4*b) (k := a-1) (x := 4*b+4) (y := 4*b-a+5)
    (by omega) 4 (by
      intro i hi
      rw [show 4*b+i+1-(a-1)=4*b-a+5-(3-i) by omega]
      have he : 4*b-a+5-(3-i)+(3-i)=4*b-a+5 := by omega
      nlinarith [Nat.mul_le_mul_left (3-i) (by omega : 4*b-a+5 ≤ 4*b+4),
        congrArg (fun z => z*(4*b+4)) he,
        congrArg (fun z => z*(4*b-a+5)) (show 4*b+i+1+(3-i)=4*b+4 by omega)])
  have he : H (b+1) a * b = H b a * (4*a-b+1) := by
    have h' := Nat.choose_succ_right_eq (4*a) (b-1)
    rwa [show 4*a-(b-1) = 4*a-b+1 by omega, show b-1+1=b by omega] at h'
  have hf : (4*b+4)^4 * H a b ≤ (4*b-a+5)^4 * H a (b+1) := by
    unfold H
    rw [mul_add 4 b 1,mul_one]
    exact h
  have hp : 0 < H a b := Nat.choose_pos (by omega)
  have hb0 : 0 < b := by omega
  have hh : 0 < (4*b-a+5)^4 := by positivity
  apply (mul_lt_mul_iff_left₀ (Nat.mul_pos hb0 hh)).mp
  calc
    _ = (H (b+1) a * b) * (4*b-a+5)^4 := by rw [mul_assoc]
    _ ≤ H a b * ((4*a-b+1)*(4*b-a+5)^4) := by
      rw [he,mul_assoc]
      exact Nat.mul_le_mul_right _ h'
    _ < H a b * (b*(4*b+4)^4) := Nat.mul_lt_mul_of_pos_left (strict_slope ha hab hb) hp
    _ = b*((4*b+4)^4 * H a b) := by ac_rfl
    _ ≤ b*((4*b-a+5)^4 * H a (b+1)) := Nat.mul_le_mul_left _ hf
    _ = _ := by ac_rfl

lemma H_strict {a b : ℕ} (ha : 81 ≤ a) (hab : a < b) (hb : b ≤ 2*a) :
    H b a < H a b := by
  induction b, hab using Nat.le_induction with
  | base => exact H_strict_step ha le_rfl (by omega) le_rfl
  | succ b hb' ih => exact H_strict_step ha (by omega) hb (ih (by omega)).le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma H_twentyseven {a : ℕ} (hl : 27 < a) (hu : a < 54) : H 54 a < H a 54 := by
  have h : ∀ i : Fin 54, 27 < i.val →
      shortC (4*i.val) 53 < shortC (4*54) (i.val-1) := by decide +kernel
  unfold H
  simp only [choose_short]
  exact h ⟨a,hu⟩ hl
