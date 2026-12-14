import ThirdWindow
open Finset OMA.S_oeis_a268298
namespace A268298

theorem even_refined {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    5 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+4 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs3,hp',_,b,m,hm,hb,hu,hl⟩ := even_restriction hp hp3 hs he
  have hs5 : 5 ≤ s := by
    by_contra! hh
    interval_cases s
    · exact cofactor_sixth hp hp3 k he
    exact cofactor_eighth hp hp3 k he
  refine ⟨hs5,hp',b,m,hm,?_,hu,hl⟩
  by_contra! hh
  rcases (by omega : b=s+2 ∨ b=s+3) with h|h
  · subst b
    exact even_middle_exclude hp hp3 (by omega) hm hl hu he
  subst b
  exact even_middle_three hp hp3 hs5 hm hl hu he

theorem cofactor_tenth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^10) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,heq,hb,_,ht⟩ := even_refined (s:=5) hp hp3 (by decide) he
  rw [show b=10 by omega] at ht
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 3^(k+1) < p^10 := (inner_endpoint (r:=8) hp hp3 (by omega) he).1
  have h9 : p^9 < 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^9) hp',pow_pos hp.pos 9]
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=2) (r:=10) hp hp3 ho (by decide) h1 (fun _ _ => one_dvd _)
      (by decide) (by decide) (by decide) h9 hm he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_period_gap (a:=1) (r:=10) hp hp3 ho (by decide) h1 h2
    (by decide) (by decide) (by decide) h9 hm he
#print axioms cofactor_tenth
