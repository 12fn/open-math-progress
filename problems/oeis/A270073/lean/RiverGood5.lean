import RiverBase5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma good_of (hs : 0≤x*y) (hd : b^2-a*c=x*y)
    (he : 4*((n:ℤ)-x^2-y^2)=4*a^2+c^2) : Good n := by
  have h₄ : (2:ℤ)^2 ∣ c^2 := ⟨(n:ℤ)-x^2-y^2-a^2,by linarith⟩
  obtain ⟨w,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h₄
  exact ofInt x y a w b hs (by linarith) (by linarith)

theorem score.good {s : State} (he : score n x y s) (hs : 0≤x*y)
    (hd : disc s=x*y) : Good n := by
  rcases he with h|h
  · exact good_of hs hd h
  exact good_of (b:=s.B) hs (by rw [mul_comm s.C];exact hd) h

theorem from_list (hs : 0≤x*y) (l : List Bool) (he : score n x y (run (start x y) l)) :
    Good n := he.good hs (invariant_start x y l)

def base (x y : ℤ) (f : Spin) : State :=
  ⟨Sector.left f x y,Sector.cross f x y,Sector.right f x y⟩

def shear (f : Spin) (i : Bool) : Spin :=
  if i then ⟨f.a+f.d,f.b,f.c+f.b,f.d⟩ else ⟨f.a,f.b+f.c,f.c,f.d+f.a⟩

lemma act (f : Spin) (i : Bool) (x y : ℤ) :
    base x y (shear f i)=step (base x y f) i := by
  cases i <;> simp [base,shear,step,nextVal,Sector.left,Sector.right,Sector.cross] <;>
    and_intros <;> ring

lemma preserve (f : Spin) (i : Bool) : pivot (shear f i)=pivot f := by
  cases i <;> simp [shear,pivot] <;> ring

end FourSquareRefinement.River
