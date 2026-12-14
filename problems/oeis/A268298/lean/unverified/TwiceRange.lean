import EvenOpp
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 4000 in
lemma twice_range_base {d : ℕ} (hd : 15 ≤ d) :
    4*(4*d).choose (2*d-1) < (8*d).choose (d-1) := by
  by_cases h : 80 ≤ d
  · simpa only [one_mul] using weighted_pair (N:=8) (K:=1) (M:=4) (J:=2) (W:=4) (l:=20)
      (u:=16) h (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have hh : ∀ z : Fin 80, 15 ≤ z.val →
      4*shortC (4*z.val) (2*z.val-1) < shortC (8*z.val) (z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact hh ⟨d,by omega⟩ hd

lemma twice_range_step {d p : ℕ} (hd : 15 ≤ d) (hp : 2*d ≤ p)
    (h : 4*(p+1).choose (2*d-1) < (2*(p+1)).choose (d-1)) :
    4*p.choose (2*d-1) < (2*p).choose (d-1) := by
  let x := p+1
  let y := x-(2*d-1)
  let z := x-(d-1)
  have hy : y+(2*d-1)=p+1 := by dsimp [y,x];omega
  have hz : z+(d-1)=p+1 := by dsimp [z,x];omega
  have h1 : x*y ≤ z^2 := by unfold x;nlinarith [Nat.mul_le_mul_left (p+1) (show y+(p+1) ≤ 2*z by omega)]
  have h2 := binom_iter_hi (n:=2*p) (k:=d-1) (x:=z) (y:=x) (by omega) 2 (by
    intro i hi
    have h3 : 2*p+i+1-(d-1)+(d-1)=2*p+i+1 := by omega
    unfold x
    nlinarith [congrArg (fun a => (p+1)*a) h3,congrArg (fun a => (2*p+i+1)*a) hz])
  have h3 := Nat.choose_mul_succ_eq p (2*d-1)
  change p.choose (2*d-1)*x=(p+1).choose (2*d-1)*y at h3
  rw [Nat.mul_succ] at h
  have hz0 : 0 < z := by omega
  apply (Nat.mul_lt_mul_left (by dsimp [x];positivity : 0 < x^2)).mp
  calc
    _ = x*y*(4*(p+1).choose (2*d-1)) := by linear_combination (norm:=ring) (4*x)*h3
    _ ≤ z^2*(4*(p+1).choose (2*d-1)) := Nat.mul_le_mul_right _ h1
    _ < _ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by positivity)) h2

lemma twice_range {d p : ℕ} (hd : 15 ≤ d) (hp : 2*d ≤ p) (hu : p ≤ 4*d) :
    4*p.choose (2*d-1) < (2*p).choose (d-1) := by
  induction hu using Nat.decreasingInduction with
  | self =>
    rw [← mul_assoc 2 4 d]
    exact twice_range_base hd
  | of_succ p _ ih => exact twice_range_step hd hp (ih (by omega))
#print axioms twice_range
