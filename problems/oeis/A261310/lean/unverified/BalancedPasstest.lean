import PassageCube
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Passage
def deficit (v α β : ℕ) := v*β - (v*α+β*(11*α-1))
def span (v α β : ℕ) := v*(11*β-1)+(v+1)*(11*α-1)

variable {α β D : ℕ}

theorem deficit_formula (ha : s+1=11*α) (hb : t+1=11*β) :
    v*α*t + (v*α+β*s) = (v+1)*β*s + v*β := by
  linarith only [congrArg (v*α * ·) hb,congrArg (v*β * ·) ha]

theorem deficit_sum (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D)) :
    0 < deficit v α β ∧ s*t*(w*d+u*D)=10*u*w*deficit v α β := by
  have heq := congrArg (10*u*w * ·) (deficit_formula (v:=v) ha hb)
  have hv : 0 < s*t*(w*d+u*D) := by positivity
  have hm : v*α+β*s < v*β := by
    apply Nat.lt_of_mul_lt_mul_left (a:=10*u*w)
    linarith only [he,heq,hv]
  unfold deficit
  rw [show 11*α-1=s by omega]
  refine ⟨Nat.sub_pos_of_lt hm,?_⟩
  rw [Nat.mul_sub]
  exact (Nat.eq_sub_of_add_eq (by linarith only [he,heq]))

theorem solve (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D))
    (hc : v*w*t*d=(v+1)*u*s*D) :
    0 < deficit v α β ∧ t*span v α β*d=10*u*(v+1)*deficit v α β ∧
      s*span v α β*D=10*v*w*deficit v α β := by
  obtain ⟨hp,hx⟩ := deficit_sum ha hb hu hw hd hs ht he
  refine ⟨hp,?_⟩
  unfold span
  rw [show 11*α-1=s by omega,show 11*β-1=t by omega]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hw
    linarith only [congrArg ((v+1) * ·) hx,congrArg (t * ·) hc]
  · apply Nat.eq_of_mul_eq_mul_left hu
    linarith only [congrArg (v * ·) hx,congrArg (s * ·) hc]

end Passage
end ZeroSpacing

