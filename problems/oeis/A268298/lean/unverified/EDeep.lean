import ETelescope
open Finset OMA.S_oeis_a268298
namespace A268298


theorem even_deep_offset {p s j m k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hj : 1 ≤ j) (hj5 : j ≤ 5) (hs : 2*j+3 ≤ s) (hm : 2*s=s+(j+1)+1+2*m)
    (hl : 2*p^(s+(j+1)+1)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+(j+1)+1))
    (he : a (3^k*p^(2*s))=1) : False := by
  have ht : 3^(k+1) ≤ p^(2*s-j)+1 := by
    have h := Nat.pow_le_pow_right hp.pos (by omega : s+(j+1)+1+1 ≤ 2*s-j)
    rw [pow_succ p (s+(j+1)+1)] at h
    have := Nat.mul_le_mul_left (p^(s+(j+1)+1)) hp'
    omega
  obtain ⟨v,hv,hv0,_,_⟩ := pure_even_obstruction hp (by omega) (by omega) (by omega : 0 < s) he
  have hps : p^s < 3^(k+1) := by have := Nat.le_mul_of_pos_right (p^s) hv0;omega
  have hi := even_precision (d:=j+1) hp (by omega) (by omega) (by omega) (by omega) hps ⟨v,by omega⟩
  have hr := even_rel_digit (j:=j) hp (by omega) (by omega) (by omega) hv (by omega) ht hi he
  exact even_offset hp hp' (by omega : 2 ≤ j+1) (by omega : 0 < m) hm hv hl hu hr he

theorem even_refined_seven {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    8 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+6 ≤ b ∧ (s+8 ≤ b ∨ m ≤ 2) ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs8,hp',b,m,hm,hb,hu,hl⟩ := even_refined_five hp hp3 hs he
  refine ⟨hs8,hp',b,m,hm,hb,?_,hu,hl⟩
  by_contra! hn
  rcases (by omega : b=s+6 ∨ b=s+7) with rfl|rfl
  · exact even_deep_offset hp (by omega) (by decide : 1 ≤ 4) (by decide) (by omega : 2*4+3 ≤ s)
      (m:=m) hm hl hu he
  exact even_deep_offset hp (by omega) (by decide : 1 ≤ 5) (by decide) (by omega : 2*5+3 ≤ s)
    (m:=m) hm hl hu he

