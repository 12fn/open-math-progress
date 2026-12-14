import ObKeep6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

lemma preserve {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) :
    ∃ (a b c : ℤ) (s t : Point), Frame f n K a b c s t ∧ 0≤b ∧ 2*b≤a ∧ a≤c ∧
      ∀ w, InSpan s t w → InSpan u v w := by
  obtain ⟨k,hl,hr⟩ := center a b h.first
  have h' := h.change k
  have he := span_turn u v k
  rcases lt_or_ge (c-2*b*k+a*k^2) a with ht|ht
  · obtain ⟨a',b',c',s,t,hs,hb,hr,hc,hz⟩ := preserve h'
    exact ⟨_,_,_,_,_,hs,hb,hr,hc,fun w hw => (he w).mp (hz w hw)⟩
  rcases le_total 0 (b-a*k) with hp|hp
  · exact ⟨_,_,_,_,_,h'.swap,hp,hr,ht,fun w hw => (he w).mp ((span_swap _ _ w).mpr hw)⟩
  exact ⟨_,_,_,_,_,h'.swap.flip,by omega,by omega,ht,fun w hw =>
    (he w).mp ((span_swap _ _ w).mpr ((span_flip _ _ w).mp hw))⟩
termination_by a.toNat
decreasing_by
  have := h.first
  omega

variable {N₀ M : ℕ}
lemma first_vec (hm : LeastMultiplier N₀ M) (h : Frame f N₀ K a b c u v) :
    ∃ (t : ℤ) (w : Point), InSpan u v w ∧ w.N=(N₀:ℤ)*t ∧ 0<t ∧ 3*t^2≤4*K ∧
      t*M≤2*K ∧ (0≤w.x*w.y → (M:ℤ)≤t) := by
  have low (t : ℤ) (w : Point) (hw : f.Contains w) (ht : w.N=(N₀:ℤ)*t)
      (hp : 0<t) (hx : 0≤w.x*w.y) : (M:ℤ)≤t := by
    have hi : Good (N₀*t.toNat) :=
      ofPoint (cone hw.choose_spec) hx (by rw [ht,Nat.cast_mul,Int.toNat_of_nonneg hp.le])
    have := hm.least t.toNat (by omega) hi
    omega
  obtain ⟨x,y,z,s,t,g,hb,hr,hc,he⟩ := preserve h
  obtain ⟨r,w,hw,hne,hxy,h₁,h₂,h₃⟩ := reduced_hit g hb hr hc
  have hp := g.first
  refine ⟨x,s,he s ⟨1,0,by simp [comb]⟩,g.nu,hp,?_,?_,low x s g.hu g.nu hp⟩
  · nlinarith only [g.det,mul_nonneg hp.le (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤x+2*y by omega)]
  exact (mul_le_mul_of_nonneg_left (low r w hw hne (hp.trans_le h₁) hxy) hp.le).trans h₃
end FourSquareRefinement.Oriented
