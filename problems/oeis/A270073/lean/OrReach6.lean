import OrValue6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia
variable {A B C d e h m : ℤ}

lemma value_spec (hk : 0<f.K) (hf : f.Fixed u v)
    (hs : Class n u.N (u.dot v) v.N d e h) :
    Optimal n (u.comb v e 0) (u.comb v h d) (value n u v d e h) := by
  have := hf.det
  exact compute_spec (class_frame hf hs (by omega))

variable {N₀ M : ℕ}
lemma value_good (hk : 0<f.K) (hf : f.Fixed u v)
    (hs : Class N₀ u.N (u.dot v) v.N d e h) :
    0<(value N₀ u v d e h).toNat ∧ Good (N₀*(value N₀ u v d e h).toNat) := by
  have := hf.det
  exact (value_spec hk hf hs).valid (class_frame hf hs (by omega)) rfl

lemma value_le (hn : 0<N₀) (hm : 0<M) (hk : 0<f.K) (hf : f.Fixed u v)
    (hw : f.Contains w) (hx : 0≤w.x*w.y) (he : w.N=(N₀:ℤ)*M)
    (hc : ∀ i j, u.comb v i j=w → IsCoprime i j) :
    ∃ d e h, Class N₀ u.N (u.dot v) v.N d e h ∧ value N₀ u v d e h≤M := by
  obtain ⟨i,j,hij⟩ := hf.full.2.2.2 w hw
  have ht : (N₀:ℤ)*M=F u.N (u.dot v) v.N i j := by
    rw [← he,← hij,norm_comb];unfold F;ring
  obtain ⟨d,e,h,Y,t,hs,hj,hi⟩ := class_of (by positivity) (hc i j hij) ht
  have hu := (value_spec hk hf hs).2.2 w (span_class hj hi hij) hx (by rw [he];positivity)
  rw [he] at hu
  exact ⟨d,e,h,hs,le_of_mul_le_mul_left hu (by positivity)⟩
end FourSquareRefinement.Oriented
