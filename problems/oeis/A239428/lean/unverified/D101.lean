import D100
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem cubic (hm : 23 ≤ m) : 530*(m+2)^3 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    have h : (m+1+2)^3 ≤ 2*(m+2)^3 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    linarith

structure Band (n G : ℕ) : Prop where
  big : 25 ≤ G
  lo : 2^(G-2) ≤ n
  hi : n < 2^(G-1)
  cube : 530*G^3 ≤ n

variable {G : ℕ}

theorem Band.square (h : Band n G) : 13250*G^2 ≤ n := by
  linarith only [h.cube,Nat.mul_le_mul_right (G^2) h.big]

theorem Band.linear (h : Band n G) : 330000*G ≤ n := by
  linarith only [h.square,Nat.mul_le_mul_right G h.big,h.big]

theorem Band.large (h : Band n G) : 8250000 ≤ n := by
  have := h.linear
  have := h.big
  omega

def startAt (n : ℕ) := 6480*(n/25920+1)
def lowerCut (n G : ℕ) := 6480*(90*n/(100*G*6480)+1)
def upperCut (n G : ℕ) := 6480*(2*startAt n/((G-4)*6480)+1)

theorem Band.ends (h : Band n G) :
    n < 4*startAt n ∧ 4*startAt n ≤ n+25920 ∧ startAt n ≤ endpoint n ∧
    n ≤ endpoint n+6480 ∧ 2*endpoint n ≤ 2^G ∧ 2^(G-4) ≤ startAt n := by
  have he : 2^(G-2)=4*2^(G-4) := by
    rw [show G-2=2+(G-4) by have := h.big;omega,pow_add];rfl
  have hh : 2^G=2*2^(G-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by have := h.big;omega)]
  have := h.large
  have := h.lo
  have := h.hi
  unfold endpoint startAt
  omega

end

end A239428.Explicit
