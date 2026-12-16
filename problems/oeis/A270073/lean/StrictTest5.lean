import StrictWide5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

theorem of_strict (hn : v.N=n) (hs : Squarefree n) (hq : v.Q=0)
    (hx : 0<v.x) (hy : 0≤v.y) (hz : v.z≠0) : pureTest n := by
  obtain ⟨d,x,y,i,j,h₁,h₂,h₃⟩ := splitPair v.x v.y
  obtain ⟨a,b,h⟩ := decompose v hq
  have hh := mul_nonneg hx.le hy
  have hr := res_strict hq hh hz
  obtain ⟨k,hk⟩ := crt_test h hn hs h₃ hr
  obtain ⟨f,t,hu,hm,hw,hf'⟩ := strict_wide x y (changeBasis h k) hx hy hz _ n hr.ne' (by omega)
  have hf : f.Contains v := ⟨t,hu⟩
  have ha (q : ℕ) (hp : q.Prime) (hq' : q%4=1) : ¬obstruction q f x y := by
    intro hb
    have : Fact q.Prime := ⟨hp⟩
    exact hk q hp hq' (hf' q (res_div hq' hu hb.1) hb)
  obtain ⟨D,M,e,u,t,hM,hd,he⟩ := splitPair (pivot f) d
  refine ⟨f,M,e*x,e*y,⟨D,hM.trans (mul_comm _ _)⟩,hm,hw,
    smaller_allowed hf hm h₁ h₂ hM hd he ha,?_⟩
  rw [← form,← cancel_cost hM hm,← mul_assoc,← mul_assoc D e,← hd,← h₁,← h₂]
  exact (fits_of hf hm hh hn).value

end FourSquareRefinement.Avoid
