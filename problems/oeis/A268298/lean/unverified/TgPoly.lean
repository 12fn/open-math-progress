import TwPowers
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tgE (s d j : ℤ) :=
  j*((s*(j-1)+d)^2-d^4-4*s*d^2)-4*d*s*(j-1)+4*s*d^2

lemma tg_resultant {s x y d S D q j : ℤ} (hd : d=y-x)
    (hS : S=x+y-1) (hq : q=x*y-s+s*D) (hj : j*q=(d*S+s)*D+S-s) :
    d*S+s-s*j ∣ tgE s d j := by
  have he : (d*S+s-s*j)*D = j*(x*y-s)-S+s := by rw [hq] at hj;linarith
  have ht : 4*(x*y)=(S+1)^2-d^2 := by rw [hS,hd];ring
  let A := d*S+s-s*j
  have h1 : 4*d^2*A*D=j*((d*S+d)^2-d^4-4*s*d^2)-4*d*(d*S)+4*s*d^2 := by
    change A*D=_ at he
    linear_combination 4*d^2*he + j*d^2*ht
  refine ⟨4*d^2*D-j*(d*S+d+(s*(j-1)+d))+4*d,?_⟩
  change tgE s d j=A*_
  unfold tgE
  rw [mul_add A,mul_sub A,show A*(4*d^2*D)=4*d^2*A*D by ring,h1]
  unfold A
  ring

set_option maxHeartbeats 1200000 in
lemma tg_check : ∀ d j : Fin 49, 2≤d.val → d.val≤8 → 4≤j.val → j.val≤6*d.val →
    tgE 1 d.val j.val≠0 ∧ tgE (-1) d.val j.val≠0 := by decide +kernel
