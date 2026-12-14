import NegApply
namespace FourSquareRefinement.Path
open Point

inductive Kind | a | b | c
  deriving DecidableEq

instance : Fintype Kind := ⟨{.a,.b,.c},by intro i; cases i <;> simp⟩

def shear (p : Point) (j : ℤ) : Kind → Point
  | .a => ⟨p.x,p.y-2*j*p.t+j^2*p.x,p.z,p.w,p.t-j*p.x⟩
  | .b => ⟨p.x,p.y,p.z-2*j*p.t+2*j^2*p.w,p.w,p.t-2*j*p.w⟩
  | .c => ⟨p.x,p.y+2*j*p.w,p.z-j*p.x,p.w,p.t⟩

lemma shearQ (p : Point) (j : ℤ) (i : Kind) : (shear p j i).Q=p.Q := by
  cases i <;> simp only [shear,Q] <;> ring

lemma undo (p : Point) (j : ℤ) (i : Kind) : shear (shear p j i) (-j) i=p := by
  cases p; cases i <;> simp only [shear] <;> congr 1 <;> ring

lemma shearScale (p : Point) (j k : ℤ) (i : Kind) :
    shear (dilate k p) j i=dilate k (shear p j i) := by
  cases i <;> simp only [shear,dilate] <;> congr 1 <;> ring

lemma null {p : Point} (hq : p.Q=0) (hn : p.N≤0) : p=⟨0,0,0,0,0⟩ := by
  obtain ⟨x,y,z,w,t⟩ := p
  simp only [Q,N] at hq hn
  have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have hy : y=0 := by nlinarith [sq_nonneg z,sq_nonneg w]
  have hw : w=0 := by nlinarith
  have ht : t=0 := by rw [hx,hw] at hq; nlinarith
  have hz : z=0 := by nlinarith
  simp [hx,hy,hz,hw,ht]

lemma rounded {x : ℤ} (hx : x≠0) (t : ℤ) : ∃ j : ℤ, 4*(t-j*x)^2 ≤ x^2 := by
  rcases lt_or_gt_of_ne hx with h|h
  · obtain ⟨j,hl,hr⟩ := center (-x) t (by omega)
    exact ⟨-j,by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]⟩
  obtain ⟨j,hl,hr⟩ := center x t h
  exact ⟨j,by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]⟩

end FourSquareRefinement.Path
