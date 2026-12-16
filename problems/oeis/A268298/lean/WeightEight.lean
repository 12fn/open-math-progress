import Weights
open Finset OMA.S_oeis_a268298
namespace A268298

def eighthWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4+x^3+x^2+x+1
  let e := x^3+1
  let f := x^6+x^5+x^4+x^3+x^2+x+1
  let g := x^8+1
  match i with
  | 0 => a*b*c*d*e*f*(x-1)
  | 1 => a*b*c*d*e*f*g
  | 2 => b*c*d*e*f*g
  | 3 => a*c*d*e*f*g
  | 4 => b*d*e*f*g
  | 5 => a*b*c*e*f*g
  | 6 => a*c*d*f*g
  | _ => a*b*c*d*e*g

set_option maxHeartbeats 800000 in
lemma eighth_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 7) :
    eighthWeight x i*(x^i-1)=eighthWeight x 0*(x^8+1) := by
  interval_cases i <;> simp only [eighthWeight] <;> ring

lemma eighth_test : ∀ i j : Fin 27, i.val%3=1%3 → j.val%3=1 →
    ¬wsum eighthWeight 6 i.val j.val 7 ≡ 0 [ZMOD 27] := by decide +kernel
#print axioms eighth_test

set_option maxHeartbeats 800000 in
lemma eighth_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 7) :
    eighthWeight x i ≡ eighthWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [eighthWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow

theorem cofactor_eighth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^8) ≠ 1 := by
  intro he
  obtain ⟨_,hp',_,b,m,heq,hb,hu,ht⟩ := even_restriction (s:=4) hp hp3 (by decide) he
  have hb8 : b=8 := by
    by_contra! h
    have h6 : b=6 := by omega
    rw [h6] at heq hu ht
    exact even_middle_exclude (s:=4) hp hp3 (by decide) heq ht hu he
  rw [hb8] at ht
  have hm : 3^(k+1) < p^8 := (inner_endpoint (r:=6) hp hp3 (by omega) he).1
  have h9 : 9*p^7 ≤ 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^7) hp']
  rcases three_classes hp hp3 with hc|hc
  · exact weight_test (r:=6) hp hp3 (by omega) h9 ht hc eighthWeight
      (eighth_identity _) eighth_mod eighth_test he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_power_gap (a:=1) (r:=8) hp hp3 (hp.odd_of_ne_two (by omega))
    (by decide) h1 h2 (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^8+1)
      ((((hc.pow 8).add_right 1).dvd_iff (dvd_refl _)).mp hh))
    (by change p^7 < _;have := pow_pos hp.pos 7;omega) hm he
#print axioms cofactor_eighth
