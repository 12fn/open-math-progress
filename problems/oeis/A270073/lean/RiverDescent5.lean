import RiverBack5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def HasStart (n : ℕ) (x y : ℤ) :=
  ∃ s : State, mixed s ∧ disc s=x*y ∧ success n x y s

lemma opposite_start {s : State} (hs : success n x y s) (hd : disc s=x*y)
    (he : s.A<0 ∧ 0<s.C ∨ 0<s.A ∧ s.C<0) : HasStart n x y := by
  rcases he with h|⟨h,h'⟩
  · exact ⟨s,h,hd,hs⟩
  refine ⟨neg s,⟨neg_neg_of_pos h,neg_pos.mpr h'⟩,?_,hs.negate⟩
  simpa [disc,neg] using hd

lemma descend (h : ¬IsSquare (x*y)) (h₀ : 0<x*y)
    (s : State) (hs : success n x y s) (hd : disc s=x*y)
    (ha : 0<s.A) (hc : 0<s.C) (hb : 0≤ s.B) : HasStart n x y := by
  have ht : s.A*s.C<s.B^2 := by unfold disc at hd;omega
  rcases le_total s.C s.A with h'|h'
  · have hg : s.C<s.B := by nlinarith
    have hp := hs.prior_ok true
    have he := (prior_disc s true).trans hd
    obtain ⟨hme,_⟩ := nonzero (show ¬IsSquare (disc (prior s true)) by rwa [he])
    rcases lt_or_gt_of_ne hme with h₁|h₁
    · exact opposite_start hp he (.inl ⟨h₁,hc⟩)
    exact descend h h₀ _ hp he h₁ hc (show 0≤ s.B-s.C by omega)
  have hg : s.A<s.B := by nlinarith
  have hp := hs.prior_ok false
  have he := (prior_disc s false).trans hd
  obtain ⟨_,hme⟩ := nonzero (show ¬IsSquare (disc (prior s false)) by rwa [he])
  rcases lt_or_gt_of_ne hme with h₁|h₁
  · exact opposite_start hp he (.inr ⟨ha,h₁⟩)
  exact descend h h₀ _ hp he ha h₁ (show 0≤ s.B-s.A by omega)
termination_by s.B.toNat
decreasing_by all_goals simp [prior];omega

end FourSquareRefinement.River
