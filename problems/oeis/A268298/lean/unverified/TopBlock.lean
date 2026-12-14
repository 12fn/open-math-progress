import SizePower
open Finset OMA.S_oeis_a268298
namespace A268298

lemma shifted_repeated {p x y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    F (x*p^r-1) (y*p^r) ≡ F (x-1) y [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p r,← mul_assoc,← mul_assoc]
    exact (F_shift_scale (a:=0) hp ho (by simp) (by positivity) (by positivity)).trans ih

lemma top_block {p h r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 2*p^r < h)
    (hu : h ≤ 3*p^r) :
    2*F (p^(r+1)-1) h ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have ht := constant_block (m:=1) (b:=r) hp (by omega : 0 < h) hu (by
    intro i hi hi'
    rintro ⟨j,rfl⟩
    rcases lt_or_ge j 3 with hh|hh
    · have := Nat.mul_le_mul_left (p^r) (show j ≤ 2 by omega);omega
    have := Nat.mul_le_mul_left (p^r) hh;omega)
  have hs := shifted_repeated hp ho hp.pos (by decide : 0 < 3) r
  rw [← pow_succ'] at hs
  exact ((ht.trans hs).mul_left 2).trans (three_signed hp)
#print axioms top_block
