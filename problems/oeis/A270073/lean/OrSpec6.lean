import OrCalc6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

theorem compute_spec {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) :
    Optimal n u v (compute a b c u v) := by
  rw [compute]
  have hz := h.change (nearest a b)
  have ha := h.first
  obtain ⟨hl,hr⟩ := centered ha b
  split
  next h₁ => exact (compute_spec hz).transfer (span_turn u v _)
  next h₁ =>
    have hc : a≤c-2*b*nearest a b+a*nearest a b^2 := by omega
    have ht := hz.swap
    have he : ∀ w, InSpan u (v.comb u 1 (-(nearest a b))) w ↔ InSpan u v w :=
      fun w => (span_swap _ _ w).trans (span_turn _ _ _ w)
    split
    next h₂ => exact (best_spec ht h₂ hr hc).transfer he
    next h₂ =>
      exact (best_spec ht.flip (by omega) (by omega) hc).transfer fun w =>
        (span_flip _ _ w).trans (he w)
termination_by a.toNat
decreasing_by omega

lemma Optimal.valid {r : ℤ} (h : Frame f n K a b c u v) (hh : Optimal n u v r)
    {N₀ : ℕ} (he : n=N₀) : 0<r.toNat ∧ Good (N₀*r.toNat) := by
  obtain ⟨hr,⟨w,⟨i,j,rfl⟩,hx,hn⟩,_⟩ := hh
  refine ⟨by omega,ofPoint (cone (combine h.hu h.hv i j).choose_spec) hx ?_⟩
  rw [hn,he,Nat.cast_mul,Int.toNat_of_nonneg hr.le]
end FourSquareRefinement.Oriented
