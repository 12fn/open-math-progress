import TwinSpin4
namespace FourSquareRefinement.Twin
variable {n : ℕ} {a b Y Z C t W u v q : ℤ}

def split (q u v : ℤ) :=
  u*v=q ∧ |u|≤v ∧ 2 ∣ v-u

lemma splitOf (C t : ℤ) : split (C^2-t^2) (|C|-|t|) (|C|+|t|) := by
  exact ⟨by nlinarith [sq_abs C,sq_abs t],by simpa using abs_sub |C| |t|,⟨|t|,by ring⟩⟩

lemma split.eq (hs : split q u v) : ∃ C t : ℤ, 0≤C ∧ 0≤t ∧ 2*C=v+u ∧ 2*t=v-u ∧
    C^2-t^2=q := by
  obtain ⟨he,hb,t,ht⟩ := hs
  have hu := abs_le.mp hb
  exact ⟨u+t,t,by omega,by omega,by omega,by omega,by rw [← he,show v=u+2*t by omega]; ring⟩

lemma sqPart (q : ℤ) (hl : -(n:ℤ)≤q) (hr : q≤(n:ℤ)) :
    ∃ d m : ℕ, Squarefree d ∧ |q|=(m:ℤ)^2*d ∧ (q=0 ∨ (d≤n ∧ m^2≤n)) := by
  obtain ⟨d,m,he,hs⟩ := Nat.sq_mul_squarefree q.natAbs
  have hv : |q|=(m:ℤ)^2*d := by rw [← Int.natCast_natAbs,← he]; push_cast; rfl
  refine ⟨d,m,hs,hv,?_⟩
  by_cases hz : q=0
  · exact Or.inl hz
  have hq : 0<q.natAbs := Int.natAbs_pos.mpr hz
  have hh : q.natAbs ≤ n := by
    have he' := abs_le.mpr ⟨hl,hr⟩
    omega
  exact Or.inr ⟨(Nat.le_of_dvd hq ⟨m^2,by rw [← he,mul_comm]⟩).trans hh,
    (Nat.le_of_dvd hq ⟨d,he.symm⟩).trans hh⟩

lemma qBounds (h : hit n b Y Z t W) (hg : Y^2+Z^2=C^2+a^2) :
    -(n:ℤ)≤C^2-t^2 ∧ C^2-t^2≤(n:ℤ) := by
  have ht := (bounds h).2.1
  have he := h.1
  constructor <;> nlinarith

lemma vBound (h : hit n b Y Z t W) (hg : Y^2+Z^2=C^2+a^2) :
    (|C|+|t|)^2≤6*(n:ℤ) := by
  obtain ⟨_,h1,h2,_⟩ := bounds h
  nlinarith [sq_abs C,sq_abs t,sq_nonneg (|C|-|t|)]

end FourSquareRefinement.Twin
