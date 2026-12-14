import Ascending
namespace FourSquareRefinement.Path
open Point

def dilate (k : ℤ) (p : Point) : Point :=
  ⟨k*p.x,k*p.y,k*p.z,k*p.w,k*p.t⟩

lemma moveDilate (p : Point) (k : ℤ) (i : Step) :
    move (dilate k p) i = dilate k (move p i) := by
  cases i <;> simp only [move,dilate] <;> congr 1 <;> ring

lemma rotateDilate (p : Point) (k : ℤ) (s : Orient) :
    rotate (dilate k p) s = dilate k (rotate p s) := by
  obtain ⟨⟨i,j⟩,⟨l,m⟩,n⟩ := s
  cases i <;> cases j <;> cases l <;> cases m <;> cases n <;>
    simp [rotate,dilate,turn]

lemma Reach.multiple {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p) :
    ∃ q, p=dilate k q := by
  induction h with
  | base b s =>
    refine ⟨rotate (seed 1 b) s,?_⟩
    rw [← rotateDilate]
    cases b <;> simp [seed,dilate]
  | @step j p h i s hs hn hw ih =>
    obtain ⟨v,rfl⟩ := ih
    exact ⟨jump v i s,by rw [jump,moveDilate,rotateDilate]; rfl⟩

lemma Reach.unit {n : ℕ} {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p)
    (hk : 0 < k) (hsf : Squarefree n) (hn : p.N=n) : k=1 := by
  obtain ⟨q,rfl⟩ := h.multiple
  have hd : k.natAbs*k.natAbs ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← sq,Int.natAbs_sq,← hn]
    exact ⟨q.N,by simp only [dilate,N]; ring⟩
  have := Nat.isUnit_iff.mp (hsf _ hd)
  omega

end FourSquareRefinement.Path
