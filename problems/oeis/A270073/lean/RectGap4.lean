import SplitMass4
namespace FourSquareRefinement.BoxCount
open Finset
variable {L M R x y : ℕ}

def P (x y : ℤ) := x*y-(x/2)*(y/2)-(x/3)*(y/3)+(x/6)*(y/6)
def slope (x : ℤ) := 6*x-3*(x/2)-2*(x/3)+x/6
def low (t : ℤ) := (3*t+2)/5
def high (t : ℤ) := (4*t+3)/5

def gap (t : ℤ) := 18*t^2+84-
  28*(P (high t) (high t)+2*P (low t) t-2*P (low t) (high t)+1)

lemma translate (x y a b : ℤ) :
    P (x+6*a) (y+6*b)=P x y+a*slope y+b*slope x+24*a*b := by
  unfold P slope
  rw [show (x+6*a)/2=x/2+3*a by omega,show (x+6*a)/3=x/3+2*a by omega,
      show (x+6*a)/6=x/6+a by omega,show (y+6*b)/2=y/2+3*b by omega,
      show (y+6*b)/3=y/3+2*b by omega,show (y+6*b)/6=y/6+b by omega]
  ring

lemma increase (t : ℤ) (ht : 0≤t) : gap t≤gap (t+30) := by
  unfold gap
  rw [show low (t+30)=low t+6*3 by unfold low; omega,
    show high (t+30)=high t+6*4 by unfold high; omega,
    show (30:ℤ)=6*5 by decide]
  rw [translate,translate,translate]
  have hu : 0≤1080*t+16200-28*(2*slope (high t)+6*slope t+2*slope (low t)+
    24*(4*4+2*3*5-2*3*4)) := by
    unfold slope high low; omega
  linarith


end FourSquareRefinement.BoxCount
