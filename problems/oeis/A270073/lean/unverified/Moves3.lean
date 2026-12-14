import SevenDecide
namespace FourSquareRefinement.Path
open Point

inductive Step
  | a | b | c | d | e | f | g
  deriving DecidableEq

instance : Fintype Step := ⟨{.a,.b,.c,.d,.e,.f,.g},by intro x; cases x <;> simp⟩

def move (p : Point) : Step → Point
  | .a => ⟨p.x,p.y+p.x-2*p.t,p.z,p.w,p.x-p.t⟩
  | .b => ⟨p.x,p.y,p.z+2*p.w-2*p.t,p.w,2*p.w-p.t⟩
  | .c => ⟨p.x,p.y+2*p.w,p.x-p.z,-p.w,p.t⟩
  | .d => ⟨p.x+2*p.w,p.y,p.y-p.z,-p.w,p.t⟩
  | .e => ⟨p.x,p.y+p.x+2*p.w-2*p.t,p.x-p.z,-p.w,p.x-p.t⟩
  | .f => ⟨p.y+2*p.w,p.x+2*p.w,p.x+p.y-p.z+2*p.w,-p.w,p.t⟩
  | .g => ⟨p.x,p.y-2*p.z,-p.z,-p.w-p.x,p.t⟩

lemma invol (p : Point) (i : Step) : move (move p i) i=p := by
  cases p
  cases i <;> simp only [move] <;> congr 1 <;> ring

lemma moveQ (p : Point) (i : Step) : (move p i).Q=p.Q := by
  cases i <;> simp only [move,Q] <;> ring

def Valid (p : Point) := p.Q=0 ∧ 0 ≤ p.x*p.y ∧ 0 < p.N
def weight (p : Point) := |p.x| + |p.y| + |p.z| + |p.w|
def Down (p : Point) (i : Step) :=
  0 ≤ (move p i).x*(move p i).y ∧ (move p i).N < p.N ∧ weight (move p i) < weight p

lemma moveValid {p : Point} (hp : Valid p) {i : Step} (hi : Down p i) :
    Valid (move p i) := by
  have hq := (moveQ p i).trans hp.1
  refine ⟨hq,hi.1,?_⟩
  by_contra! h
  let v := move p i
  change v.N ≤ 0 at h
  change v.Q=0 at hq
  have hz : v=⟨0,0,0,0,0⟩ := by
    cases he : v with
    | mk x y z w t =>
      rw [he,N] at h
      rw [he,Q] at hq
      have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
      have hy : y=0 := by nlinarith [sq_nonneg z,sq_nonneg w]
      have hw : w=0 := by nlinarith
      have ht : t=0 := by rw [hx,hw] at hq; nlinarith
      have hz : z=0 := by nlinarith
      simp [hx,hy,hw,ht,hz]
  have hn := hp.2.2
  have ht : move v i=p := invol p i
  rw [← ht,hz] at hn
  cases i <;> norm_num [move,N] at hn

end FourSquareRefinement.Path
