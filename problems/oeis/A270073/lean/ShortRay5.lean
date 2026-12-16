import ShortCubic5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

def ray (p : ℕ) (a v : Point) := ∃ c : ℤ, ∃ b : Point, v=a.comb b c p

lemma ray_self (a : Point) (p : ℕ) : ray p a a := by
  exact ⟨1,⟨0,0,0,0,0⟩,by cases a;simp [comb]⟩

lemma ray_turn (h : ray p a u) (g : ray p a v) (r s : ℤ) :
    ray p a (u.comb v r s) := by
  obtain ⟨i,b,rfl⟩ := h
  obtain ⟨j,c,rfl⟩ := g
  exact ⟨r*i+s*j,b.comb c r s,by simp only [comb,Point.mk.injEq];and_intros <;> ring⟩

lemma ray_trans (h : ray p a u) (g : ray p u v) : ray p a v := by
  obtain ⟨i,b,rfl⟩ := h
  obtain ⟨j,c,rfl⟩ := g
  exact ⟨j*i,b.comb c j 1,by simp only [comb,Point.mk.injEq];and_intros <;> ring⟩

lemma ray_norm (hn : (p:ℤ) ∣ a.N) (h : ray p a v) : (p:ℤ) ∣ v.N := by
  obtain ⟨i,b,rfl⟩ := h
  rw [norm_comb]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hn _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _)

lemma ray_reverse (hp : p.Prime) (h : ray p a v) (hn : 0<v.N) (hs : v.N<(p:ℤ)^2) :
    ray p v a := by
  obtain ⟨c,b,rfl⟩ := h
  have hc : ¬(p:ℤ) ∣ c := by
    rintro ⟨k,rfl⟩
    have hh : (p:ℤ)^2 ∣ (a.comb b (p*k) p).N := by
      rw [norm_comb]
      exact ⟨k^2*a.N+2*k*(a.dot b)+b.N,by ring⟩
    exact hs.not_ge (Int.le_of_dvd hn hh)
  obtain ⟨i,j,hij⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hc
  refine ⟨j,a.comb b i (-j),?_⟩
  cases a
  simp only [comb,Point.mk.injEq]
  rename_i x y z w t
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -x*hij
  · linear_combination -y*hij
  · linear_combination -z*hij
  · linear_combination -w*hij
  linear_combination -t*hij

end FourSquareRefinement.Shortest
