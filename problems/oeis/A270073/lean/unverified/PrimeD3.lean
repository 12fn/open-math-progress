import Plus67
namespace FourSquareRefinement.Blade

variable {D n H g : ℕ}

lemma primeTable (hD : simpleD D) (hp : D.Prime) (hn : n%2=1) (hr : IsSquare (-(D:ZMod n))) :
    rep4 D n := by
  have hd' : 0 < (D:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,he⟩ :=
    reducedOfRoot (by omega : 0<n) hd' (by simpa using hr)
  have h1 : a*n=(a*u+b*v)^2+D*v^2 := by linear_combination a*he+v^2*hd
  have h2 : c*n=(b*u+c*v)^2+D*u^2 := by linear_combination c*he+u^2*hd
  have no (k : ℕ) : ¬ excluded D k := by
    intro h
    have h' : D=35 ∨ D=51 ∨ D=115 ∨ D=187 ∨ D=235 ∨ D=427 := by unfold excluded at h; omega
    rcases h' with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hp
  rcases simpleClass hD ha hb hab hac hl hd with h|h|h|⟨⟨x,hx⟩,⟨y,hy⟩⟩|h|h
  · subst a
    exact ⟨2*(1*u+b*v),2*v,by linear_combination -4*h1⟩
  · subst a
    exact ⟨_,_,h1.symm⟩
  · subst c
    exact ⟨_,_,h2.symm⟩
  · rw [hx,hy] at he
    have : (2:ℤ) ∣ n := ⟨x*u^2+b*u*v+y*v^2,by rw [he]; ring⟩
    omega
  · exact (no _ h).elim
  exact (no _ h).elim

theorem primeRoot (hD : simpleD D) (hp : D.Prime) (hH : H%2=1)
    (he : H=g^2*n) (hs : Squarefree n) :
    RNorm D H ↔ IsSquare (-(D:ZMod n)) := by
  subst H
  have hg : g≠0 := by rintro rfl; simp at hH
  have ho : n%2=1 := by
    by_contra hu
    have ht := dvd_mul_of_dvd_right (show 2 ∣ n by omega) (g^2)
    omega
  have h1 : RNorm D ((g:ℚ)^2) := ⟨g,0,by ring⟩
  rw [Nat.cast_mul,Nat.cast_pow,h1.cancel (by positivity)]
  constructor
  · intro h
    simpa using RNorm.roots (d:=D) hs (by simpa using h)
  intro hr
  exact (clearNorm hD ho).mpr (primeTable hD hp ho hr)

end FourSquareRefinement.Blade
