import TwoPeak
open Finset OMA.S_oeis_a268298
namespace A268298

theorem double_peaks {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hf1 : 1 < f) (hx1 : 1 < x) (hne : f ≠ x)
    (hw : ∃ c : ℕ, c ∣ M ∧ 1<c ∧ c ≠ f ∧ c ≠ x)
    (hu : 729 ≤ u) (hq : 4*u ≤ q) (hP : 3^(k+1)*M=2*u*q)
    (hzu : min (3^(k+1)*g) f = u) (hzv : min (3^(k+1)*y) x = 2*u)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ u/192) :
    a (3^k*M) ≠ 1 := by
  intro he
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have h8 : 8*u^2 ≤ 3^(k+1)*M := by rw [hP];nlinarith
  have h9 : 9*(u/192)^2 ≤ 3^(k+1)*M := by
    nlinarith [Nat.pow_le_pow_left (show 2*(u/192) ≤ u by omega) 2]
  have h := two_peak_tail (u:=u) hm h3 hf hx hf1 hx1 hne hw (by omega : 0 < u/192)
    (by omega) h8 h9 hs he
  dsimp only at h
  rw [hP,mag_prod (by omega : 0 < u) (show 2*u*q=u*(2*q) by ring)] at h
  have hg : 0 < g := Nat.pos_of_mul_pos_left (hf.symm ▸ hm : 0 < f*g)
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.symm ▸ hm : 0 < x*y)
  have hU := abs_G_big ht hf1 hg (by omega : 3 ≤ u) (by omega : 3*u ≤ 2*(2*q))
    (by rw [show u*(2*q)=2*u*q by ring,← hP,← hf];ring) hzu
  have hV := abs_G_big ht hx1 hy (by omega : 3 ≤ 2*u) (by omega : 3*(2*u) ≤ 2*q)
    (by rw [← hP,← hx];ring) hzv
  rw [mag_prod (by omega : 0 < u) rfl] at hU
  rw [mag_prod (by omega : 0 < 2*u) rfl] at hV
  refine double_tail_exclude hu (by omega : 2*u ≤ q) h.1 h.2.1 h.2.2 ?_
  unfold U V
  rw [← Int.natCast_natAbs] at hU hV
  omega
#print axioms double_peaks
