import WeightEight
open Finset OMA.S_oeis_a268298
namespace A268298

def fifthWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4-x^3+x^2-x+1
  match i with
  | 0 => (x-1)*c*b
  | 1 => a*c*b*d
  | 2 => c*b*d
  | 3 => a*c*d
  | _ => b*d

lemma fifth_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 4) :
    fifthWeight x i*(x^i-1)=fifthWeight x 0*(x^5+1) := by
  interval_cases i <;> simp only [fifthWeight] <;> ring

lemma fifth_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 4) :
    fifthWeight x i ≡ fifthWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [fifthWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow | apply Int.ModEq.neg

lemma fifth_test : ∀ i j : Fin 27, i.val%3=2%3 → j.val%3=1 →
    ¬wsum fifthWeight 3 i.val j.val 4 ≡ 0 [ZMOD 27] := by decide +kernel

def seventhWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4+x^3+x^2+x+1
  let e := x^3+1
  let g := x^7+1
  match i with
  | 0 => a*b*c*d*e*(x-1)
  | 1 => a*b*c*d*e*g
  | 2 => b*c*d*e*g
  | 3 => a*c*d*e*g
  | 4 => b*d*e*g
  | 5 => a*b*c*e*g
  | _ => a*c*d*g

set_option maxHeartbeats 600000 in
lemma seventh_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 6) :
    seventhWeight x i*(x^i-1)=seventhWeight x 0*(x^7+1) := by
  interval_cases i <;> simp only [seventhWeight] <;> ring

lemma seventh_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 6) :
    seventhWeight x i ≡ seventhWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [seventhWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow

lemma seventh_test : ∀ i j : Fin 27, i.val%3=1%3 → j.val%3=1 →
    ¬wsum seventhWeight 5 i.val j.val 6 ≡ 0 [ZMOD 27] := by decide +kernel
#print axioms seventh_test
