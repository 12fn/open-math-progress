import EOffset
open Finset OMA.S_oeis_a268298
namespace A268298


theorem even_refined_five {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    8 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+6 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs6,hp',b,m,hm,hb,hu,hl⟩ := even_refined_four hp hp3 hs he
  have hs8 : 8 ≤ s := by
    by_contra! hh
    interval_cases s
    · exact cofactor_twelfth hp hp3 k he
    exact cofactor_fourteenth hp hp3 k he
  refine ⟨hs8,hp',b,m,hm,?_,hu,hl⟩
  by_contra! hn
  rw [show b=s+4+1 by omega] at hm hu hl
  have h0 : 0 < p := hp.pos
  have ht : 3^(k+1) ≤ p^(2*s-3)+1 := by
    have h := Nat.pow_le_pow_right hp.pos (by omega : s+4+1+1 ≤ 2*s-3)
    rw [pow_succ p (s+4+1)] at h
    have := Nat.mul_le_mul_left (p^(s+4+1)) hp'
    omega
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) hs he
  have hr := even_fourth_digit hp hp3 (by omega) (by omega) hv ht he
  exact even_offset hp (by omega) (by decide : 2 ≤ 4) (by omega : 0 < m) hm hv hl hu hr he

