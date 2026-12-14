import TwinDiv4
namespace FourSquareRefinement.Twin
variable {n : ℕ} {a b Y Z C t W u v q : ℤ}

def chart (n d : ℕ) (b a u v : ℤ) :=
  0≤b ∧ 2*b^2≤(n:ℤ) ∧ v^2≤6*(n:ℤ) ∧
  split ((n:ℤ)-3*b^2-a^2) u v ∧ Squarefree d ∧
  (∃ m : ℕ, |u*v|=(m:ℤ)^2*d ∧ (u*v=0 ∨ (d≤n ∧ m^2≤n))) ∧
  ∃ C t Y W c h k : ℤ, 2*C=v+u ∧ 2*t=v-u ∧ spin a C Y c h k ∧
    sector ((n:ℤ)-3*b^2) b Y t W

lemma chartGood {d : ℕ} (hh : chart n d b a u v) : Good n := by
  obtain ⟨_,_,_,⟨hs,_⟩,_,_,C,t,Y,W,c,h,k,hc,ht,hr,he⟩ := hh
  obtain ⟨Z,hz⟩ := unspin hr
  have hq : C^2-t^2=u*v := by
    rw [show u=C-t by omega,show v=C+t by omega]; ring
  exact good (b:=b) (Y:=Y) (Z:=Z) (t:=t) (W:=W) ⟨by linarith,he⟩

lemma chartOf (hb : 0≤b) (hh : hit n b Y Z t W) (hg : Y^2+Z^2=C^2+a^2) :
    ∃ d : ℕ, chart n d b a (|C|-|t|) (|C|+|t|) := by
  have hq : (n:ℤ)-3*b^2-a^2=C^2-t^2 := by linarith [hh.1]
  have hp := splitOf C t
  have hu := qBounds hh hg
  obtain ⟨d,m,hd,hm,hl⟩ := sqPart _ hu.1 hu.2
  obtain ⟨c,h,k,hk⟩ := short (C:=|C|) (a:=a) (by rwa [sq_abs] : Y^2+Z^2=|C|^2+a^2)
  refine ⟨d,hb,(bounds hh).1,vBound hh hg,by rwa [hq],hd,
    ⟨m,by rw [hp.1]; exact hm,by rw [hp.1]; exact hl⟩,|C|,|t|,Y,W,c,h,k,
    by ring,by ring,hk,?_⟩
  simpa only [sector,sq_abs] using hh.2

theorem criterion : Good n ↔ ∃ (d : ℕ) (b a u v : ℤ), chart n d b a u v := by
  refine ⟨?_,fun ⟨_,_,_,_,_,h⟩ => chartGood h⟩
  intro h
  obtain ⟨b,Y,Z,t,W,hb,_,hh⟩ := exactHit.mp h
  obtain ⟨d,hd⟩ := chartOf hb hh (C:=Y) (a:=Z) rfl
  exact ⟨d,_,_,_,_,hd⟩

end FourSquareRefinement.Twin
