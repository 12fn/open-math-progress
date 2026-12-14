import JSub4
namespace FourSquareRefinement.Sublattice
open TwentySix
variable {u v : ℤ} {n : ℕ}

lemma k53 (hn : (n:ℤ)=K u v) (hd : 53 ∣ u-4*v) : Good n := by
  rcases le_or_gt (u*v) 0 with h|h
  · exact ofK u v h hn
  obtain ⟨r,hr⟩ := hd
  have hu : u=53*r+4*v := by omega
  have hs : 0≤(28*u+47*v)*(106*u) := by nlinarith [sq_nonneg u]
  rw [hu] at hn hs
  exact ofInt (28*r+3*v) (106*r+8*v) (-36*r-5*v) (27*r+2*v) (32*r+2*v)
    (by linarith) (by rw [hn,K]; ring) (by ring)

lemma k11 (hn : (n:ℤ)=K u v) (hd : 11 ∣ u+5*v) (hl : 17*v^2≤12*u*v) : Good n := by
  rcases le_or_gt (u*v) 0 with h|h
  · exact ofK u v h hn
  obtain ⟨r,hr⟩ := hd
  have hu : u=11*r-5*v := by omega
  have hs : 0≤(8*u+7*v)*(12*u-17*v) := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (right_ne_zero_of_mul h.ne'))
    rw [show (8*u+7*v)*(12*u-17*v)*v^2=(8*u*v+7*v^2)*(12*u*v-17*v^2) by ring]
    exact mul_nonneg (by nlinarith) (by linarith)
  rw [hu] at hn hs
  exact ofInt (-8*r+3*v) (-12*r+7*v) (6*r-2*v) (19*r-7*v) (-18*r+7*v)
    (by linarith) (by rw [hn,K]; ring) (by ring)

lemma k41 (hn : (n:ℤ)=K u v) (hd : 41 ∣ u-2*v) (hl : u*v≤2*v^2) : Good n := by
  rcases le_or_gt (u*v) 0 with h|h
  · exact ofK u v h hn
  obtain ⟨r,hr⟩ := hd
  have hu : u=41*r+2*v := by omega
  have hs : 0≤(20*v-10*u)*(14*u+95*v) := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (right_ne_zero_of_mul h.ne'))
    rw [show (20*v-10*u)*(14*u+95*v)*v^2=(20*v^2-10*u*v)*(14*u*v+95*v^2) by ring]
    exact mul_nonneg (by linarith) (by nlinarith)
  rw [hu] at hn hs
  exact ofInt (10*r) (-14*r-3*v) (-90*r-5*v) (-3*r) (20*r)
    (by linarith) (by rw [hn,K]; ring) (by ring)


end FourSquareRefinement.Sublattice
