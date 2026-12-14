import TightSearch4
namespace FourSquareRefinement.Sublattice
open TwentySix
variable {u v : ℤ} {n : ℕ}

lemma smallUV (h : u^2<4*v^2) : -2*v^2<u*v ∧ u*v<2*v^2 := by
  constructor <;> nlinarith [sq_nonneg (u-2*v),sq_nonneg (u+2*v)]

lemma j25 (hn : (n:ℤ)=J u v) (hd : 25 ∣ u-2*v) : Good n := by
  rcases le_or_gt (4*v^2) (u^2) with h|h
  · exact ofJ u v h hn
  obtain ⟨h1,h2⟩ := smallUV h
  obtain ⟨r,hr⟩ := hd
  have hu : u=25*r+2*v := by omega
  rw [hu] at hn h h1 h2
  exact ofInt (15*r+4*v) (-25*r) (-12*r-2*v) (-16*r-v) (-3*r+2*v)
    (by linarith) (by rw [hn,J]; ring) (by ring)

lemma j29 (hn : (n:ℤ)=J u v) (hd : 29 ∣ u) : Good n := by
  rcases le_or_gt (4*v^2) (u^2) with h|h
  · exact ofJ u v h hn
  obtain ⟨h1,h2⟩ := smallUV h
  obtain ⟨r,hr⟩ := hd
  rw [hr] at hn h h1 h2
  exact ofInt (-9*r+2*v) (24*r+2*v) (25*r-2*v) (20*r+v) (28*r)
    (by nlinarith) (by rw [hn,J]; ring) (by ring)

lemma j29b (hn : (n:ℤ)=J u v) (hd : 29 ∣ u-9*v) : Good n := by
  rcases le_or_gt (4*v^2) (u^2) with h|h
  · exact ofJ u v h hn
  obtain ⟨h1,h2⟩ := smallUV h
  obtain ⟨r,hr⟩ := hd
  have hu : u=29*r+9*v := by omega
  rw [hu] at hn h h1 h2
  exact ofInt (-12*r-2*v) (21*r+9*v) (-29*r-9*v) (-16*r-3*v) (-26*r-6*v)
    (by nlinarith) (by rw [hn,J]; ring) (by ring)

lemma j55 (hn : (n:ℤ)=J u v) (hd : 55 ∣ u-8*v) : Good n := by
  rcases le_or_gt (4*v^2) (u^2) with h|h
  · exact ofJ u v h hn
  obtain ⟨h1,h2⟩ := smallUV h
  obtain ⟨r,hr⟩ := hd
  have hu : u=55*r+8*v := by omega
  rw [hu] at hn h h1 h2
  exact ofInt (5*r) (45*r+4*v) (52*r+10*v) (36*r+5*v) (63*r+10*v)
    (by nlinarith) (by rw [hn,J]; ring) (by ring)


end FourSquareRefinement.Sublattice
