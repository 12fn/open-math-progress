import HalfBound
namespace FourSquareRefinement.Spin

theorem halfTriple {v : Point} (hq : v.Q=0)
    (hn : 1000000<v.N) (h : ¬Balanced v) :
    ∃ p q r : Point, Triple v p q r := by
  obtain ⟨f,g,hv,hf,hfg,hs⟩ := halfDirections hq (by omega)
  obtain ⟨hb,p,a,hp⟩ := halfMate (negative hv) hn (by linarith [Kbound f]) h
  obtain ⟨hg,ht⟩ := halfBound hv (by omega) hf hfg hs hb
  obtain ⟨_,q,b,hq'⟩ := halfMate hv hn hg h
  obtain ⟨_,r,c,hr⟩ := halfMate (shifted hv) hn ht h
  exact ⟨p,q,r,matesTriple hv hp hq' hr⟩

theorem balancedLarge {v : Point} (hv : v.Q=0) (hn : cutoff<v.N) : Balanced v := by
  by_contra h
  obtain ⟨p,q,r,ht⟩ := halfTriple hv (by unfold cutoff at hn; omega) h
  obtain ⟨w,hw⟩ := primitiveDual (noHalfPrim hv (by unfold cutoff at hn; omega) h)
  exact hn.not_ge (ht.boundedNorm hv hw)

end FourSquareRefinement.Spin
#print axioms FourSquareRefinement.Spin.balancedLarge
