import SubResidue4
namespace FourSquareRefinement.Norm22
variable {x y a b u v : ℤ} {n : ℕ}

def F (x y : ℤ) := x^2+22*y^2
def S (x y : ℤ) := (2*y-x)*(2*x+31*y)

lemma ofRoot (hn : 0<n) (hr : IsSquare (-22:ZMod n))
    (ho : (n:ZMod 8)=1 ∨ (n:ZMod 8)=7) : ∃ u v, (n:ℤ)=F u v := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,he⟩ := reducedOfRoot hn
    (by decide : (0:ℤ)<22) (by simpa using hr)
  have ha' : a≤5 := by nlinarith
  have hb' : b≤2 := by omega
  have hc : (a=1 ∧ b=0 ∧ c=22) ∨ (a=2 ∧ b=0 ∧ c=11) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd ⊢ <;> omega
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [he,F]; ring⟩
  rw [castForm he 8] at ho
  have hm : ∀ u v : ZMod 8, let z := 2*u^2+2*0*u*v+11*v^2
    ¬(z=1 ∨ z=7) := by decide
  exact (hm _ _ (by simpa using ho : 2*(u:ZMod 8)^2+2*0*u*v+11*v^2=1 ∨
    2*(u:ZMod 8)^2+2*0*u*v+11*v^2=7)).elim

lemma good (hn : (n:ℤ)=F u v) (hd : 7 ∣ u-2*v) (hs : 0≤S u v) : Good n := by
  obtain ⟨r,hr⟩ := hd
  have hu : u=7*r+2*v := by omega
  rw [hu] at hn hs
  unfold S at hs
  exact ofInt (2*r) (-2*r-5*v) (-4*r-v) (-5*r) (6*r)
    (by linarith) (by rw [hn,F]; ring) (by ring)

lemma product (a b x y : ℤ) : F a b*F x y=F (a*x-22*b*y) (a*y+b*x) := by
  unfold F; ring

lemma negRight (x y : ℤ) : F x (-y)=F x y := by simp [F]


end FourSquareRefinement.Norm22
