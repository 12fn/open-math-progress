import Coordinate
namespace FourSquareRefinement.Spin
open Point

def cutoff : ℤ := 4 * 560000000^2

lemma Triple.boundedNorm {v p q r : Point} (h : Triple v p q r) (hv : v.Q=0)
    {w : Point} (hw : v.polar w=2) : v.N ≤ cutoff := by
  have hx := h.coordinate hv hw (e:=⟨0,1,0,0,0⟩) (by simp [Box])
  have hy := h.coordinate hv hw (e:=⟨1,0,0,0,0⟩) (by simp [Box])
  have hz := h.coordinate hv hw (e:=⟨0,0,0,1,0⟩) (by simp [Box])
  have hw' := h.coordinate hv hw (e:=⟨0,0,1,0,0⟩) (by simp [Box])
  simp only [polar,abs_le,mul_zero,mul_one,zero_add,add_zero,sub_zero] at hx hy hz hw'
  unfold N cutoff
  nlinarith

theorem splitLarge {v : Point} (hv : v.Q=0) (hn : cutoff<v.N) : Split v := by
  by_contra h
  obtain ⟨p,q,r,ht⟩ := threeMates hv (by unfold cutoff at hn; omega) h
  obtain ⟨w,hw⟩ := primitiveDual (noSplitPrim hv (by unfold cutoff at hn; omega) h)
  exact hn.not_ge (ht.boundedNorm hv hw)

end FourSquareRefinement.Spin
#print axioms FourSquareRefinement.Spin.splitLarge
