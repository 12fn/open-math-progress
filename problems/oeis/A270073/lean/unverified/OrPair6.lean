import OrSignPair6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma composition {x y z w a b : ℤ} (hn : 0<n) (hk : 0<K)
    (hx : A*(n*a)=x^2+K*z^2) (hy : A*(n*b)=y^2+K*w^2)
    (hd : n ∣ x*w+y*z) (hne : x*w+y*z≠0) : K≤A^2*a*b := by
  have h₁ : n^2≤(x*w+y*z)^2 := Int.le_of_dvd (sq_pos_of_ne_zero hne) (pow_dvd_pow_of_dvd hd _)
  have h₂ : (x*y-K*z*w)^2+K*(x*w+y*z)^2=A^2*a*b*n^2 := by
    linear_combination -(y^2+K*w^2)*hx-A*(n*a)*hy
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  rw [← h₂]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left h₁ hk.le)

lemma opposite {x y a b : ℤ} (hn : 0<N₀) (hk : 0<K)
    (hd : u.N*v.N-(u.dot v)^2=K)
    (hp : 0< u.N) (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y)
    (h : Pick N₀ M K u v s i j a) (g : Pick N₀ M K u v (-s) x y b) :
    (M:ℤ)≤a ∨ (M:ℤ)≤b ∨ K≤u.N^2*a*b := by
  by_cases he : along u v i j*y+along u v x y*j=0
  · exact (successful hu hv hp he).imp h.low (fun h' => Or.inl (g.low h'))
  have hh : (N₀:ℤ) ∣ along u v i j*y+along u v x y*j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold along
    rw [Int.cast_add,Int.cast_mul,h.line,Int.cast_mul,g.line]
    ring
  have hx := along_norm hd i j
  have hy := along_norm hd x y
  rw [h.norm] at hx
  rw [g.norm] at hy
  exact .inr (.inr (composition (by exact_mod_cast hn) hk hx hy hh he))
end FourSquareRefinement.Oriented
