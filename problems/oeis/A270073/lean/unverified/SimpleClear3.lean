import DTable3
namespace FourSquareRefinement.Blade
variable {D n : ℕ}

def rep4 (D n : ℕ) := ∃ x y : ℤ, x^2+D*y^2=4*n

lemma clearCore (h : simpleD D) (hn : n%2=1) (hs : Squarefree n) (hr : RNorm D n) :
    rep4 D n := by
  have hD : 0 < (D:ℤ) := by unfold simpleD at h; omega
  have hi := RNorm.roots (d:=D) hs (by simpa)
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,he⟩ :=
    reducedOfRoot (by omega : 0<n) hD (by simpa using hi)
  have h1 : a*n=(a*u+b*v)^2+D*v^2 := by linear_combination a*he+v^2*hd
  have h2 : c*n=(b*u+c*v)^2+D*u^2 := by linear_combination c*he+u^2*hd
  have hx : RNorm D (n:ℤ) := by simpa
  have hn' : (n:ℤ)≠0 := by omega
  rcases simpleClass h ha hb hab hac hl hd with h|h|h|⟨⟨x,hx⟩,⟨y,hy⟩⟩|h|h
  · subst a
    exact ⟨2*(1*u+b*v),2*v,by linear_combination -4*h1⟩
  · subst a
    exact ⟨_,_,h1.symm⟩
  · subst c
    exact ⟨_,_,h2.symm⟩
  · rw [hx,hy] at he
    have : (2:ℤ) ∣ n := ⟨x*u^2+b*u*v+y*v^2,by rw [he]; ring⟩
    omega
  · apply False.elim
    apply excludedBad h
    rw [← Int.cast_natCast (R:=ℚ) a.toNat,Int.toNat_of_nonneg ha.le]
    exact RNorm.takeCoeff hn' hx h1
  · apply False.elim
    apply excludedBad h
    rw [← Int.cast_natCast (R:=ℚ) c.toNat,Int.toNat_of_nonneg (le_trans ha.le hac)]
    exact RNorm.takeCoeff hn' hx h2

theorem clearNorm (h : simpleD D) (hn : n%2=1) :
    RNorm D n ↔ rep4 D n := by
  constructor
  · intro hr
    obtain ⟨m,g,rfl,hs⟩ := Nat.sq_mul_squarefree n
    have hg : 0<g := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hn
    have hm : m%2=1 := by
      by_contra hu
      have ht := dvd_mul_of_dvd_right (show 2 ∣ m by omega) (g^2)
      omega
    have h1 : RNorm D ((g:ℚ)^2) := ⟨g,0,by ring⟩
    push_cast at hr
    obtain ⟨x,y,he⟩ := clearCore h hm hs ((h1.cancel (by positivity)).mp hr)
    exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*he⟩
  rintro ⟨x,y,he⟩
  have ht : (x:ℚ)^2+D*(y:ℚ)^2=4*n := by exact_mod_cast he
  exact ⟨x/2,y/2,by linear_combination ht/4⟩

end FourSquareRefinement.Blade
