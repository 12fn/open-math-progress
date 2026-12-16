import OrConj6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma anchor {d t w z : ℤ} (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hy : 2*b*w+a*z=0) (ht : c*z+2*d*w=t^2)
    (hk : 0<K) (hd : (a*d-b*c)^2+(a^2+b^2)*(z^2+w^2)=K)
    (hc : IsCoprime (a^2+b^2) (N₀:ℤ)) (hs : IsSquare (-(K:ZMod N₀))) :
    (M:ℤ)^2≤4*(a^2+b^2)^2*K := by
  let P : Point := ⟨a,0,b,0,0⟩
  let R : Point := ⟨c,z,d,w,t⟩
  have hp : P.Q=0 := by simp [Q,P]
  have hr : R.Q=0 := sub_eq_zero.mpr (by simpa [P,R] using ht)
  have ho : P.polar R=0 := by
    simp only [P,R,polar];linear_combination hy
  have he : P.N*R.N-(P.dot R)^2=K := by
    simp only [P,R,N,Point.dot];linear_combination hd
  obtain ⟨f,_,i,j,_,hi,hj⟩ := Clifford.common hp hr ho (show 0<P.delta R by rwa [delta,he])
  have h₁ : P.N=a^2+b^2 := by simp [P,N]
  have h₂ : 0≤(axis P R).x*(axis P R).y := by
    have hxy : (axis P R).x*(axis P R).y=(a^2+b^2)*b^2*t^2 := by
      simp only [axis,P,R,comb,N,Point.dot]
      linear_combination (a^2+b^2)*b^2*ht-(a^2+b^2)*b*d*hy
    rw [hxy];positivity
  rw [← h₁] at hc ⊢
  exact paired_bound hm hn (show f.Contains P from ⟨i,hi⟩) ⟨j,hj⟩ hk he hc hs (by simp [P]) h₂
end FourSquareRefinement.Oriented
