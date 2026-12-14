import Sign26
namespace FourSquareRefinement.TwentySix

lemma ofJ {n : ℕ} (x y : ℤ) (hs : 4*y^2 ≤ x^2) (he : (n:ℤ)=J x y) : Good n :=
  ofInt (x+2*y) (x-2*y) (2*y) y x (by linarith) (by rw [he]; unfold J; ring) (by ring)

lemma ofK {n : ℕ} (x y : ℤ) (hs : x*y ≤ 0) (he : (n:ℤ)=K x y) : Good n :=
  ofInt (2*x) (-y) (x+2*y) y (2*y) (by linarith) (by rw [he]; unfold K; ring) (by ring)

lemma ij {n : ℕ} {a b x y : ℤ} (h : Balanced a b) (he : (n:ℤ)=I a b*J x y) : Good n := by
  obtain ⟨t,ht,hs⟩ := signJ h x y
  apply ofJ _ _ hs
  rw [he]; unfold I J; rw [← ht]; ring

lemma ik {n : ℕ} {a b x y : ℤ} (h : Balanced a b) (he : (n:ℤ)=I a b*K x y) : Good n := by
  obtain ⟨t,ht,hs⟩ := signK h x y
  apply ofK _ _ hs
  rw [he]; unfold I K; rw [← ht]; ring

lemma ji {n : ℕ} {a b x y : ℤ} (h : Balanced (2*a) b) (he : (n:ℤ)=J a b*I x y) : Good n := by
  obtain ⟨t,ht,hs⟩ := signJ h x (2*y)
  apply ofJ (a*x-13*t*y) (t*x+2*a*y) (by linarith)
  rw [he]; unfold I J; rw [← ht]; ring

lemma jh {n : ℕ} {a b x y : ℤ} (h : Balanced (2*a) b) (he : (n:ℤ)=J a b*H x y) : Good n := by
  obtain ⟨t,ht,hs⟩ := signK h (2*y) (-x-y)
  apply ofK (2*a*y+t*(3*x+y)) (-a*(x+y)+t*(4*y-x)) (by linarith)
  rw [he]; unfold H J K; rw [← ht]; ring

end FourSquareRefinement.TwentySix
