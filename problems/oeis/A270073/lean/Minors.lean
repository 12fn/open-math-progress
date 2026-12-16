import Plane
namespace FourSquareRefinement.Spin

lemma minorXY {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.Y j-f.X j*f.Y h = (f.a*f.b-f.c*f.d)*(h.omegaPair j) := by
  simp only [omegaPair,X,Y] at *
  linear_combination (-f.a*h.b+f.d*h.c)*hj - (-f.a*j.b+f.d*j.c)*hh

lemma minorXZ {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.Z j-f.X j*f.Z h = f.c^2*(h.omegaPair j) := by
  simp only [omegaPair,X,Z] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.c*h.c-f.c*h.d+f.d*h.c)*hj - (-f.a*j.b+f.b*j.a-f.c*j.c-f.c*j.d+f.d*j.c)*hh

lemma minorXW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.W j-f.X j*f.W h = f.b^2*(h.omegaPair j) := by
  simp only [omegaPair,X,W] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.b*h.b-f.c*h.d+f.d*h.c)*hj - (-f.a*j.b+f.b*j.a-f.b*j.b-f.c*j.d+f.d*j.c)*hh

lemma minorYZ {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Y h*f.Z j-f.Y j*f.Z h = f.a^2*(h.omegaPair j) := by
  simp only [omegaPair,Y,Z] at *
  linear_combination (-f.a*h.a-f.a*h.b+f.b*h.a-f.c*h.d+f.d*h.c)*hj - (-f.a*j.a-f.a*j.b+f.b*j.a-f.c*j.d+f.d*j.c)*hh

lemma minorYW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Y h*f.W j-f.Y j*f.W h = f.d^2*(h.omegaPair j) := by
  simp only [omegaPair,Y,W] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.c*h.d+f.d*h.c-f.d*h.d)*hj - (-f.a*j.b+f.b*j.a-f.c*j.d+f.d*j.c-f.d*j.d)*hh

lemma minorZW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Z h*f.W j-f.Z j*f.W h = -(f.a*f.b+f.c*f.d)*(h.omegaPair j) := by
  simp only [omegaPair,Z,W] at *
  linear_combination (f.b*h.a+f.d*h.c)*hj - (f.b*j.a+f.d*j.c)*hh

end FourSquareRefinement.Spin
