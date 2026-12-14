import Rounding
namespace FourSquareRefinement.Spin
open Point

def Balanced (v : Point) :=
  ∃ u w : Point, u.Q=0 ∧ w.Q=0 ∧ u.polar w=0 ∧ u.comb w 1 1=v ∧
    0 < u.N ∧ 2*u.N ≤ v.N ∧ 0 < w.N ∧ 2*w.N ≤ v.N

lemma polarBasis {p q : Point} (hp : p.Q=0) (hq : q.Q=0) (ho : p.polar q=0)
    (a b c d : ℤ) : (p.comb q a b).polar (p.comb q c d)=0 := by
  simp [polarLeft,polarRight,polarSwap q p,diagonal,hp,hq,ho]

lemma halfLine {v u : Point} (hv : v.Q=0) (hu : u.Q=0) (ho : v.polar u=0)
    (hn : 1000000<v.N) (hd : 0<v.disc u) (hb : 2*|v.dot u| ≤ v.N)
    (hf : v.disc u ≤ 1000*v.N) (hm : 3*v.disc u ≤ v.N*u.N) : Balanced v := by
  have he : v.N*u.N=|v.dot u|^2+v.disc u := by rw [disc,sq_abs]; ring
  have hr : 0 < |v.dot u| := by
    by_contra! h
    have hz : |v.dot u|=0 := le_antisymm h (abs_nonneg _)
    rw [hz] at he; nlinarith
  have hn' : 0 < v.N := by omega
  have hu' : 0 < u.N := pos_of_mul_pos_right (by omega : 0 < v.N*u.N) hn'.le
  have hl : ∃ k : ℤ, 0<k ∧ 2*(k^2*u.N) ≤ v.N ∧
      2*(v.N-2*k*|v.dot u|+k^2*u.N) ≤ v.N := by
    rcases lt_or_ge (16*|v.dot u|) v.N with h|h
    · exact roundLow hn' hr h he hm
    exact roundHigh hn hb h he hf
  obtain ⟨k,hk,h₁,h₂⟩ := hl
  obtain ⟨s,hs,ht⟩ : ∃ s : ℤ, s^2=k^2 ∧ s*(v.dot u)=k*|v.dot u| := by
    rcases le_total 0 (v.dot u) with h|h
    · exact ⟨k,rfl,by rw [abs_of_nonneg h]⟩
    · exact ⟨-k,neg_sq _,by rw [abs_of_nonpos h];ring⟩
  let a := v.comb u 0 s
  let b := v.comb u 1 (-s)
  have ha : a.N=k^2*u.N := by simp [a,Point.norm_comb,hs]
  have hc : b.N=v.N-2*k*|v.dot u|+k^2*u.N := by
    dsimp [b]
    rw [Point.norm_comb,neg_sq,hs]; linarith only [ht]
  refine ⟨a,b,cone_comb hv hu ho _ _,cone_comb hv hu ho _ _,polarBasis hv hu ho _ _ _ _,?_,
    by rw [ha]; positivity,by rwa [ha],?_,by rwa [hc]⟩
  · simp only [a,b,comb]; congr 1 <;> ring
  · have hd' : v.disc b=k^2*v.disc u := by
      unfold b
      rw [disc,Point.norm_comb,show v.dot (v.comb u 1 (-s))=v.N-s*(v.dot u) by
        simp only [Point.dot,N,comb]; ring,← hs,disc]
      ring
    have ht' : 0<v.N*b.N := by
      have ht'' : 0<v.disc b := hd'.symm ▸ mul_pos (sq_pos_of_ne_zero hk.ne') hd
      unfold disc at ht''
      nlinarith [sq_nonneg (v.dot b)]
    exact pos_of_mul_pos_right ht' hn'.le

end FourSquareRefinement.Spin
