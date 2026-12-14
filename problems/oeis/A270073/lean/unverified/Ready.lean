import Neg
import Pos
namespace FourSquareRefinement.Frame

def Ready (n : ℕ) (p : Frame) (pos : Bool) : Prop :=
  ∃ a t z w l : ℤ, p.a=2*a ∧ p.t=2*t ∧ p.s=z+w ∧ p.d=z-w ∧
    p.C+4*l^2=8*(n:ℤ) ∧ (if pos then a^2 ≤ l^2 else l^2 ≤ a^2)

lemma readyParity {n : ℕ} {a z w l : ℤ}
    (h : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ)) : 2 ∣ a-l := by
  have he := congrArg (fun x : ℤ => (x:ZMod 2)) h
  push_cast at he
  have hz : ∀ a z w l u : ZMod 2, a^2+2*z^2+2*w^2+l^2=2*u → a=l := by decide
  exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hz _ _ _ _ _ he)).symm

lemma ofReadyMinus {n : ℕ} {p : Frame} (hb : p.F=4*(n:ℤ))
    (hr : Ready n p false) : Good n := by
  obtain ⟨a,t,z,w,l,ha,ht,hs,hd,hc,hl⟩ := hr
  change l^2 ≤ a^2 at hl
  simp only [C,F,ha,hs,hd,ht] at hb hc
  have hn : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hc
  obtain ⟨y,hy⟩ := readyParity hn
  have he : a = l+2*y := by omega
  rw [he] at hb hn hl
  exact ofInt (l+y) y z w t (by nlinarith) (by linarith) (by linarith)

lemma ofReadyPlus {n : ℕ} {p : Frame} (hb : p.posF=4*(n:ℤ))
    (hr : Ready n p true) : Good n := by
  obtain ⟨a,t,z,w,l,ha,ht,hs,hd,hc,hl⟩ := hr
  change a^2 ≤ l^2 at hl
  simp only [C,posF,ha,hs,hd,ht] at hb hc
  have hn : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hc
  obtain ⟨y,hy⟩ := readyParity hn
  have he : a = l+2*y := by omega
  rw [he] at hb hn hl
  exact ofInt (-y) (l+y) z w t (by nlinarith) (by linarith) (by linarith)

lemma readyOfGood {n : ℕ} (hg : Good n) :
    (∃ p : Frame, p.posF=4*(n:ℤ) ∧ Ready n p true) ∧
    (∃ p : Frame, p.F=4*(n:ℤ) ∧ Ready n p false) := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := hg
  rw [← sq] at ht
  constructor
  · refine ⟨⟨2*((y:ℤ)-x),z+w,z-w,2*t⟩,?_,(y:ℤ)-x,t,z,w,x+y,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [posF]; linear_combination -4*hn - 8*ht
    · simp only [C]; linear_combination -8*hn
    · simp only [if_true]; nlinarith [show (0:ℤ) ≤ x*(y:ℤ) by positivity]
  · refine ⟨⟨2*((x:ℤ)+y),z+w,z-w,2*t⟩,?_,(x:ℤ)+y,t,z,w,(x:ℤ)-y,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [F]; linear_combination -4*hn + 8*ht
    · simp only [C]; linear_combination -8*hn
    · change ((x:ℤ)-y)^2 ≤ ((x:ℤ)+y)^2
      nlinarith [show (0:ℤ) ≤ x*(y:ℤ) by positivity]

end FourSquareRefinement.Frame
