import KSub4
namespace FourSquareRefinement.Sublattice
open TwentySix
variable {u v : ℤ} {n : ℕ}

def Jmiss (u v : ℤ) :=
  u^2<4*v^2 ∧ ¬25 ∣ u-2*v ∧ ¬25 ∣ u+2*v ∧ ¬29 ∣ u ∧
    ¬29 ∣ u-9*v ∧ ¬29 ∣ u+9*v ∧ ¬55 ∣ u-8*v ∧ ¬55 ∣ u+8*v

def Kmiss (u v : ℤ) :=
  0<u*v ∧ ¬53 ∣ u-4*v ∧ (11 ∣ u+5*v → 12*u*v<17*v^2) ∧
    (41 ∣ u-2*v → 2*v^2<u*v)

lemma missedJ (hn : (n:ℤ)=J u v) (hf : ¬Good n) : Jmiss u v := by
  have hn' : (n:ℤ)=J u (-v) := by simpa [J] using hn
  exact ⟨lt_of_not_ge (fun h => hf (ofJ _ _ h hn)),fun h => hf (j25 hn h),
    fun h => hf (j25 hn' (by omega)),fun h => hf (j29 hn h),fun h => hf (j29b hn h),
    fun h => hf (j29b hn' (by omega)),fun h => hf (j55 hn h),fun h => hf (j55 hn' (by omega))⟩

lemma missedK (hn : (n:ℤ)=K u v) (hf : ¬Good n) : Kmiss u v :=
  ⟨lt_of_not_ge (fun h => hf (ofK _ _ h hn)),fun h => hf (k53 hn h),
    fun hd => lt_of_not_ge (fun h => hf (k11 hn hd h)),
    fun hd => lt_of_not_ge (fun h => hf (k41 hn hd h))⟩

lemma missed26 (hn : 0<n) (hr : IsSquare (-26:ZMod n))
    (ho : (n:ZMod 8)=5 ∨ (n:ZMod 8)=7) (hf : ¬Good n) :
    (∃ u v, (n:ℤ)=J u v ∧ Jmiss u v) ∨ (∃ u v, (n:ℤ)=K u v ∧ Kmiss u v) := by
  rcases ofRoot26 hn hr ho with ⟨x,y,h⟩|⟨x,y,h⟩
  · exact .inl ⟨x,y,h,missedJ h hf⟩
  exact .inr ⟨x,y,h,missedK h hf⟩

lemma principal14 (hn : (n:ℤ)=Seven.I u v) (hd : 23 ∣ u-4*v)
    (hs : 0≤(2*u+15*v)*(22*u+4*v)) : Good n := by
  obtain ⟨r,hr⟩ := hd
  have hu : u=23*r+4*v := by omega
  rw [hu] at hn hs
  exact ofInt (-2*r-v) (-22*r-4*v) (4*r+3*v) (-5*r+2*v) (2*r+4*v)
    (by linarith) (by rw [hn,Seven.I]; ring) (by ring)


end FourSquareRefinement.Sublattice
