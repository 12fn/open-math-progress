import OrRoot6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

structure Pick (N₀ M : ℕ) (K : ℤ) (u v : Point) (s : ZMod N₀) (i j a : ℤ) : Prop where
  pos : 0<a
  small : 3*a^2≤4*K
  bound : a*M≤2*K
  norm : (u.comb v i j).N=(N₀:ℤ)*a
  line : ((u.N*i+u.dot v*j:ℤ):ZMod N₀)=s*j
  low : 0≤(u.comb v i j).x*(u.comb v i j).y → (M:ℤ)≤a

theorem choose_root (hm : LeastMultiplier N₀ M) (hn : 0<N₀) (hu : f.Contains u)
    (hv : f.Contains v) (hk : 0<K) (hd : u.N*v.N-(u.dot v)^2=K)
    (hc : IsCoprime u.N (N₀:ℤ)) (hs : s^2=-(K:ZMod N₀)) :
    ∃ i j a, Pick N₀ M K u v s i j a := by
  have : NeZero N₀ := ⟨hn.ne'⟩
  obtain ⟨r,t,hr,he⟩ := line_param hc hs hd
  have h : Frame f 1 K u.N (u.dot v) v.N u v :=
    ⟨hu,hv,by decide,hd,hk,by simp,by simp,by simp⟩
  have ht := take_line h (show 0<(N₀:ℤ) by positivity) he
  rw [mul_one] at ht
  obtain ⟨a,w,⟨x,y,hxy⟩,hw,ha,h₁,h₂,h₃⟩ := first_vec hm ht
  have hq : u.comb v (N₀*x+r*y) y=w := by
    rw [← hxy]
    simp only [comb];congr 1 <;> ring
  refine ⟨N₀*x+r*y,y,a,ha,h₁,h₂,by rw [hq,hw],?_,?_⟩
  · rw [show u.N*((N₀:ℤ)*x+r*y)+u.dot v*y =
        N₀*(u.N*x)+(u.N*r+u.dot v)*y by ring,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,hr]
    simp
  rw [hq];exact h₃
end FourSquareRefinement.Oriented
