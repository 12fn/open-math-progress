import CoreRoot
namespace FourSquareRefinement.Core
variable {H n : ℕ}

def Eleven (H : ℕ) := ∃ a b : ℤ, a^2+11*b^2=4*H
def Two (H : ℕ) := ∃ x y : ℤ, x^2-2*y^2=H

lemma elevenRoot (hn : n%2=1) (hr : IsSquare (-11 : ZMod n)) : Eleven n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D:=11) (by omega : 0<n) (by decide) (by simpa)
  have ha' : a ≤ 3 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have h : (a=1 ∧ b=0 ∧ c=11) ∨ (a=2 ∧ b=1 ∧ c=6) ∨ (a=3 ∧ b=1 ∧ c=4) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨2*u,2*v,by rw [he]; ring⟩
  · have : (2:ℤ) ∣ n := ⟨u^2+u*v+3*v^2,by rw [he]; ring⟩
    omega
  exact ⟨u+4*v,u,by rw [he]; ring⟩

lemma twoRoot (hn : 0<n) (hr : IsSquare (2 : ZMod n)) : Two n := by
  obtain ⟨x,y,_,he⟩ := Seven.pellTwo hn hr
  exact ⟨2*x+y,x+y,by rw [he]; ring⟩

lemma extract {a b d m : ℤ} (ho : H%2=1) (hm : m≠0) (he : a^2+d*b^2=(H:ℤ)*m^2) :
    ∃ n g : ℕ, H=g^2*n ∧ n%2=1 ∧ Squarefree n ∧ IsSquare ((-d:ℤ):ZMod n) := by
  obtain ⟨n,g,hg,hs⟩ := Nat.sq_mul_squarefree H
  have hk : n%2=1 := by
    by_contra hf
    have hd : 2 ∣ H := hg.symm ▸ dvd_mul_of_dvd_right (by omega : 2 ∣ n) (g^2)
    omega
  have hg' : 0 < g := by by_contra! hf; rw [show g=0 by omega] at hg; simp at hg; omega
  refine ⟨n,g,hg.symm,hk,hs,roots hs (mul_ne_zero (by positivity : (g:ℤ)≠0) hm) (a:=a) (b:=b) ?_⟩
  rw [he,← hg]
  push_cast
  ring

lemma clearEleven {a b m : ℤ} (ho : H%2=1) (hm : m≠0)
    (he : a^2+11*b^2=(H:ℤ)*m^2) : Eleven H := by
  obtain ⟨n,g,rfl,hn,_,hr⟩ := extract ho hm he
  obtain ⟨x,y,h⟩ := elevenRoot hn (by simpa using hr)
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

lemma clearTwo {a b m : ℤ} (ho : H%2=1) (hm : m≠0)
    (he : a^2-2*b^2=(H:ℤ)*m^2) : Two H := by
  obtain ⟨n,g,rfl,hn,_,hr⟩ := extract (a:=a) (b:=b) (d:=-2) ho hm (by linarith)
  obtain ⟨x,y,h⟩ := twoRoot (by omega : 0<n) (by simpa using hr)
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

end FourSquareRefinement.Core
