import ThreeMates
namespace FourSquareRefinement.Point

lemma polarSwap (p q : Point) : p.polar q=q.polar p := by unfold polar; ring
lemma diagonal (p : Point) : p.polar p=2*p.Q := by unfold polar Q; ring
lemma polarRight (x y z : Point) (a b : ℤ) :
    x.polar (y.comb z a b) = a*(x.polar y)+b*(x.polar z) := by
  unfold polar comb; ring
lemma polarLeft (x y z : Point) (a b : ℤ) :
    (x.comb y a b).polar z = a*(x.polar z)+b*(y.polar z) := by
  unfold polar comb; ring

end FourSquareRefinement.Point
namespace FourSquareRefinement.Spin
open Point

def volume (p q r : Point) := 2*(p.polar q)*(p.polar r)*(q.polar r)

def coefficient (p q r x : Point) :=
  (q.polar r)*(-(q.polar r)*(p.polar x)+(p.polar r)*(q.polar x)+(p.polar q)*(r.polar x))

def project (p q r x : Point) : Point :=
  (x.comb p (volume p q r) (-(coefficient p q r x))).comb
    (q.comb r (coefficient q p r x) (coefficient r p q x)) 1 (-1)

def restrict (p q r x y : Point) := x.polar (project p q r y)

lemma expansion (p q r x y : Point) :
    restrict p q r x y = volume p q r*(x.polar y) -
      coefficient p q r y*(x.polar p)-coefficient q p r y*(x.polar q)-
        coefficient r p q y*(x.polar r) := by
  simp only [restrict,project,polarRight]; ring

lemma symmetry (p q r x y : Point) : restrict p q r x y=restrict p q r y x := by
  rw [expansion,expansion]
  simp only [coefficient,polarSwap x p,polarSwap x q,polarSwap x r,polarSwap y p,
    polarSwap y q,polarSwap y r,polarSwap r p,polarSwap r q,polarSwap q p,polarSwap y x]
  ring

variable {v p q r : Point}

lemma Triple.ne (h : Triple v p q r) : volume p q r ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) h.pq.1) h.pr.1) h.qr.1

lemma Triple.orthogonal (h : Triple v p q r) (x : Point) :
    p.polar (project p q r x)=0 ∧ q.polar (project p q r x)=0 ∧
    r.polar (project p q r x)=0 := by
  change restrict p q r p x=0 ∧ restrict p q r q x=0 ∧ restrict p q r r x=0
  simp only [expansion,coefficient,volume,polarSwap r p,polarSwap r q,polarSwap q p,
    diagonal,h.nullP,h.nullQ,h.nullR]
  constructor
  · ring
  constructor <;> ring

lemma Triple.onV (h : Triple v p q r) (x : Point) :
    v.polar (project p q r x)=volume p q r*(v.polar x) := by
  change restrict p q r v x=_
  simp [expansion,polarSwap v p,polarSwap v q,polarSwap v r,h.polarP,h.polarQ,h.polarR]

lemma Triple.twice (h : Triple v p q r) (x y : Point) :
    (project p q r x).polar (project p q r y)=volume p q r*restrict p q r x y := by
  obtain ⟨hp,hq,hr⟩ := h.orthogonal x
  change restrict p q r (project p q r x) y=_
  rw [expansion,polarSwap _ p,polarSwap _ q,polarSwap _ r,hp,hq,hr,
    polarSwap _ y,← restrict,← symmetry p q r x y]
  ring

end FourSquareRefinement.Spin
