import TailReplay
namespace Cup
open Tail

def oneStack (x : V) (a : ℕ) : Config := fun p => if p = x then a else 0

def segment (i n : ℕ) : Config := fun p =>
  if p = line p.length ∧ i ≤ p.length ∧ p.length < i+n then 1 else 0

lemma segment_nonzero {i n p} (h : segment i n p ≠ 0) :
    p = line p.length ∧ i ≤ p.length ∧ p.length < i+n := by simpa [segment] using h

lemma segment_sum (i a b) : segment i (a+b) = segment i a + segment (i+a) b := by
  funext p
  simp only [segment,Pi.add_apply]
  split_ifs <;> grind

lemma segment_one (i) : segment i 1 = oneStack (line i) 1 := by
  funext p
  have he : p = line p.length ∧ i ≤ p.length ∧ p.length < i+1 ↔ p = line i := by
    constructor
    · rintro ⟨e,h1,h2⟩; rwa [show i = p.length by omega]
    · rintro rfl; simp
  simp only [segment,oneStack,he]

lemma fuse {x y : V} {a b h : ℕ} (hx : x.length ≤ h) (hy : y.length ≤ h)
    (hb : 0 < b) (hd : dist x y = a) : Reach h (oneStack x a + oneStack y b) (oneStack y (a+b)) := by
  by_cases ha : a=0
  · rw [ha]; have e : oneStack x 0 = 0 := by funext; simp [oneStack]
    rw [e,zero_add,zero_add]; exact Reach.refl' _
  have ne : x ≠ y := by rintro rfl; rw [dist_self] at hd; omega
  have r := Reach.single (oneStack x a+oneStack y b) x y hx hy (by simp [oneStack,ne,ha])
    (by simp [oneStack,ne.symm];omega) (by simp [oneStack,ne,hd])
  have eq : move (oneStack x a+oneStack y b) x y = oneStack y (a+b) := by
    funext p; simp only [move,oneStack,Pi.add_apply]; split_ifs <;> grind
  rwa [eq] at r

lemma ends {h i n : ℕ} (hl : i+n ≤ h+1) (hn : 0 < n) :
    Reach h (segment i n) (oneStack (line i) n) ∧
    Reach h (segment i n) (oneStack (line (i+n-1)) n) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      simp only [zero_add,segment_one,Nat.add_sub_cancel]
      exact ⟨Reach.refl' _,Reach.refl' _⟩
    constructor
    · have r := (ih (i := i+1) (by omega) (by omega)).2
      rw [show i+1+n-1=i+n by omega] at r
      rw [show n+1=1+n by omega,segment_sum,segment_one,add_comm (oneStack _ _)]
      have ap : Apart (segment (i+1) n) (oneStack (line i) 1) := by
        intro p hp
        have := segment_nonzero hp
        have ne : p ≠ line i := by rintro rfl; simp at this
        simp [oneStack,ne]
      apply (r.frame ap).trans'
      rw [add_comm 1 n]
      apply fuse (by simp;omega) (by simp;omega) (by decide)
      rw [dist_comm]
      simpa using distStem (show i ≤ i+n by omega) []
    · rw [segment_sum,segment_one]
      have ap : Apart (segment i n) (oneStack (line (i+n)) 1) := by
        intro p hp
        have := segment_nonzero hp
        have ne : p ≠ line (i+n) := by rintro rfl; simp at this
        simp [oneStack,ne]
      apply ((ih (i := i) (by omega) (by omega)).1.frame ap).trans'
      rw [show i+(n+1)-1=i+n by omega]
      apply fuse (by simp;omega) (by simp;omega) (by decide)
      simpa using distStem (show i ≤ i+n by omega) []

theorem gather {h i n k : ℕ} (hl : i+n ≤ h+1) (hk : i ≤ k) (hk' : k < i+n) :
    Reach h (segment i n) (oneStack (line k) n) := by
  by_cases l : k=i
  · subst k; exact (ends hl (by omega)).1
  by_cases r : k=i+n-1
  · subst k; exact (ends hl (by omega)).2
  let a := k-i
  let b := i+n-1-k
  have ea : i+a=k := by unfold a;omega
  have eb : a+1+b=n := by unfold a b;omega
  have left : Reach h (segment i (a+1)) (oneStack (line k) (a+1)) := by
    simpa only [show i+(a+1)-1=k by omega] using
      (ends (i := i) (n := a+1) (h := h) (by omega) (by omega)).2
  have right := (ends (i := k+1) (n := b) (h := h) (by omega) (by omega)).2
  rw [← eb, segment_sum,show i+(a+1)=k+1 by omega]
  have ap : Apart (segment i (a+1)) (segment (k+1) b) := by
    intro p hp
    have := segment_nonzero hp
    simp [segment,show ¬k+1 ≤ p.length by omega]
  apply (left.frame ap).trans'
  have aq : Apart (segment (k+1) b) (oneStack (line k) (a+1)) := by
    intro p hp
    have := segment_nonzero hp
    have ne : p ≠ line k := by rintro rfl; simp at this
    simp [oneStack,ne]
  rw [add_comm]
  apply (right.frame aq).trans'
  rw [add_comm (a+1) b]
  apply fuse (by simp;omega) (by simp;omega) (by omega)
  rw [dist_comm]
  have e := distStem (show k ≤ k+1+b-1 by omega) []
  simp only [List.append_nil,List.length_nil] at e
  omega

/-- Collect an interval and transfer the result to an occupied destination. -/
theorem send_segment {h i n k : ℕ} {y : V} {d : Config}
    (hl : i+n ≤ h+1) (hk : i ≤ k) (hk' : k < i+n) (hy : y.length ≤ h)
    (hd : dist (line k) y = n) (ha : Apart (segment i n) d) (hn : d y ≠ 0) :
    Reach h (segment i n+d) (upd d y (d y+n)) := by
  have h0 : d (line k)=0 := ha _ (by simp [segment,hk,hk'])
  have ne : y ≠ line k := by rintro rfl;contradiction
  apply ((gather hl hk hk').frame ha).trans'
  have r := Reach.single (oneStack (line k) n + d) (line k) y (by simp; omega) hy
    (by simp [oneStack,h0];omega) (by simp [oneStack,ne,hn]) (by simp [oneStack,h0,hd])
  have eq : move (oneStack (line k) n+d) (line k) y = upd d y (d y+n) := by
    funext p
    by_cases e : p=line k
    · simp [move,upd,e,ne.symm,h0]
    by_cases f : p=y
    · simp [move,oneStack,upd,f,ne,h0,add_comm]
    · simp [move,oneStack,upd,e,f]
  rwa [eq] at r

end Cup
