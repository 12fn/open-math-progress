import FastPath
namespace FourSquareRefinement.Blade

structure Six where
  u : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  j : ℤ
  v : ℤ

def rel (s : Six) := s.u*s.v-s.p*s.j+s.q*s.r

def wedge (f g : Spin) : Six :=
  ⟨f.a*g.b-f.b*g.a, f.a*g.c-f.c*g.a, f.a*g.d-f.d*g.a,
   f.b*g.c-f.c*g.b, f.b*g.d-f.d*g.b, f.c*g.d-f.d*g.c⟩

lemma pivot {s : Six} (h : rel s=0) :
    ∃ m i j k a b c : ℤ, s.u=m*i ∧ s.p=m*j ∧ s.q=m*k ∧
      a*i+b*j+c*k=1 ∧ i*s.v-j*s.j+k*s.r=0 := by
  obtain ⟨m,i,j,k,a,b,c,hi,hj,hk,hh⟩ := Spin.splitTriple s.u s.p s.q
  by_cases hm : m=0
  · obtain ⟨g,x,y,u,v,hx,hy,he⟩ := Spin.splitPair s.j s.v
    exact ⟨0,x,y,0,u,v,0,by simp [hi,hm],by simp [hj,hm],by simp [hk,hm],
      by simpa using he,by rw [hx,hy]; ring⟩
  refine ⟨m,i,j,k,a,b,c,hi,hj,hk,hh,?_⟩
  apply mul_left_cancel₀ hm
  unfold rel at h
  rw [hi,hj,hk] at h
  linear_combination h

lemma pair {s : Six} (h : rel s=0) : ∃ f g, wedge f g=s := by
  obtain ⟨m,i,j,k,a,b,c,hi,hj,hk,hh,ht⟩ := pivot h
  refine ⟨⟨0,i,j,k⟩,⟨-m,-b*s.r-c*s.j,a*s.r-c*s.v,a*s.j+b*s.v⟩,?_⟩
  suffices he : wedge ⟨0,i,j,k⟩ ⟨-m,-b*s.r-c*s.j,a*s.r-c*s.v,a*s.j+b*s.v⟩ =
      ⟨s.u,s.p,s.q,s.r,s.j,s.v⟩ from he
  simp only [wedge,Six.mk.injEq]
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  · linear_combination s.r*hh-c*ht
  · linear_combination s.j*hh+b*ht
  · linear_combination s.v*hh-a*ht

end FourSquareRefinement.Blade
