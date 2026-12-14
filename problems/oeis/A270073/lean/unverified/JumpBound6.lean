import JumpRep6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

lemma Rep.size (h : Rep n x y s) : 2*s.A^2≤(n:ℤ)-x^2-y^2 := by
  have hh := mul_self_le_mul_self (by positivity) h.hs
  rw [mul_mul_mul_comm,← sq |s.A|,sq_abs] at hh
  nlinarith only [hh,h.he]

lemma Rep.cap (h : Rep n x y s) : Nearest.cap s n.sqrt := by
  have hh := h.hd
  unfold disc at hh
  constructor <;> apply root_bound
  · linarith only [h.size,sq_nonneg x,sq_nonneg y,Nat.cast_nonneg (α:=ℤ) n]
  nlinarith only [hh,h.he,sq_nonneg (2*s.A-s.C),sq_nonneg (x-y),h.pos]

def costBound (n : ℕ) (x y : ℤ) (l : List ℤ) :=
  ∀ i : ℕ, i+2≤l.length → 8*16^i*(x*y)<(n:ℤ)-x^2-y^2

structure Record (n : ℕ) (x y : ℤ) (t : State) (l : List ℤ) : Prop where
  mix : mixed t
  hd : disc t=x*y
  he : 4*((n:ℤ)-x^2-y^2)=4*(replay t l).A^2+(replay t l).C^2
  cen : l≠[] → 2*|t.B|≤ t.C ∧ t.C≤n.sqrt
  hl : costBound n x y l
  hb : bounded n.sqrt l

lemma Rep.record (h : Rep n x y s) : ∃ t l, Record n x y t l := by
  obtain ⟨ha,hc⟩ := nonzero (s:=s) (by rw [h.hd];exact h.ns)
  rcases lt_or_gt_of_ne ha with ho|ho
  · have ht := h.hs
    have := abs_nonneg s.A
    exact ⟨s,[],⟨ho,by omega⟩,h.hd,h.he,by simp,by simp [costBound],by simp [bounded]⟩
  obtain ⟨t,l,hm,hd,ht,hc,he,hl,hb⟩ := reduce h.pos h.ns s h.hd ho h.cap
  refine ⟨t,l,hm,hd,by rw [he];exact h.he,fun _ => ⟨ht,hc⟩,?_,hb⟩
  intro i hi
  linarith only [hl i hi,h.size]

lemma Record.good {l : List ℤ} (h : Record n x y t l) (hp : 0≤x*y) : Good n :=
  score.good (s:=replay t l) (.inl h.he) hp ((replay_disc _ _).trans h.hd)

end FourSquareRefinement.Nearest
