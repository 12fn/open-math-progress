import NegativeDrop
namespace FourSquareRefinement.Path
open Point

abbrev Turn := Bool × Bool
abbrev Orient := Turn × Turn × Bool
def turn (s : Turn) (x y : ℤ) : ℤ × ℤ :=
  let p := if s.1 then (y,x) else (x,y)
  if s.2 then (-p.1,-p.2) else p

def rotate (p : Point) (s : Orient) :=
  let a := turn s.1 p.x p.y
  let b := turn s.2.1 p.z p.w
  Point.mk a.1 a.2 b.1 b.2 (if s.2.2 then -p.t else p.t)

lemma rotateTwice (p : Point) (s : Orient) : rotate (rotate p s) s=p := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩,m⟩ := s
  cases p; cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp [rotate,turn]

lemma turnInv (s : Turn) (x y : ℤ) :
    (turn s x y).1*(turn s x y).2=x*y ∧
    (turn s x y).1^2+(turn s x y).2^2=x^2+y^2 ∧
    |(turn s x y).1| + |(turn s x y).2| = |x| + |y| := by
  obtain ⟨i,j⟩ := s
  cases i <;> cases j <;> simp [turn,add_comm,mul_comm]

lemma invariants (p : Point) (s : Orient) :
    (rotate p s).Q=p.Q ∧ (rotate p s).x*(rotate p s).y=p.x*p.y ∧
    (rotate p s).N=p.N ∧ weight (rotate p s)=weight p := by
  obtain ⟨ha,hb,hc⟩ := turnInv s.1 p.x p.y
  obtain ⟨hd,he,hf⟩ := turnInv s.2.1 p.z p.w
  simp only [rotate,Q,N,weight]
  rw [mul_assoc (2:ℤ),ha,hd,hb,hc]
  split <;> simp only [neg_sq,true_and,mul_assoc] <;>
    constructor <;> linarith

lemma rotValid {p : Point} (hp : Valid p) (s : Orient) : Valid (rotate p s) := by
  obtain ⟨h,h',h'',_⟩ := invariants p s
  rwa [Valid,h,h',h'']

def Sorted (p : Point) := 0 ≤ p.x ∧ p.x ≤ p.y ∧ |p.w| ≤ p.z ∧ 0 ≤ p.t

lemma sortFirst {x y : ℤ} (h : 0 ≤ x*y) :
    ∃ s : Turn, 0 ≤ (turn s x y).1 ∧ (turn s x y).1 ≤ (turn s x y).2 := by
  rcases mul_nonneg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · rcases le_total x y with h|h
    · exact ⟨(false,false),hx,h⟩
    exact ⟨(true,false),hy,h⟩
  · rcases le_total x y with h|h
    · exact ⟨(true,true),neg_nonneg.mpr hy,neg_le_neg h⟩
    exact ⟨(false,true),neg_nonneg.mpr hx,neg_le_neg h⟩

lemma sortLast (z w : ℤ) :
    ∃ s : Turn, |(turn s z w).2| ≤ (turn s z w).1 := by
  rcases le_total |w| |z| with h|h
  · rcases le_total 0 z with hz|hz
    · exact ⟨(false,false),by simpa [turn,abs_of_nonneg hz] using h⟩
    exact ⟨(false,true),by simpa [turn,abs_of_nonpos hz] using h⟩
  rcases le_total 0 w with hw|hw
  · exact ⟨(true,false),by simpa [turn,abs_of_nonneg hw] using h⟩
  exact ⟨(true,true),by simpa [turn,abs_of_nonpos hw] using h⟩

lemma sortPoint {p : Point} (hp : Valid p) : ∃ s : Orient, Sorted (rotate p s) := by
  obtain ⟨a,hx,hy⟩ := sortFirst hp.2.1
  obtain ⟨b,hz⟩ := sortLast p.z p.w
  rcases le_total 0 p.t with h|h
  · exact ⟨⟨a,b,false⟩,hx,hy,hz,h⟩
  exact ⟨⟨a,b,true⟩,hx,hy,hz,neg_nonneg.mpr h⟩

end FourSquareRefinement.Path
