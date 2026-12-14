import NormCore
namespace FourSquareRefinement.Core

variable {H : ℕ} {U s : ℤ}

theorem switch (ho : H%2=1) (h : (H:ℤ)=U^2+22*s^2) : Eleven H ↔ Two H := by
  have hu : U≠0 := by rintro rfl; norm_num at h; omega
  constructor
  · rintro ⟨M,l,he⟩
    obtain ⟨m,hm,hne⟩ : ∃ m : ℤ, m^2+11*l^2=4*H ∧ 2*U-m≠0 := by
      by_cases hm : 2*U-M=0
      · exact ⟨-M,by rwa [neg_sq],by omega⟩
      exact ⟨M,he,hm⟩
    apply clearTwo (a:=U*m-2*H) (b:=11*s*l) ho hne
    linear_combination 11*l^2*h+(U^2-H)*hm
  rintro ⟨X,Y,he⟩
  obtain ⟨x,hx,hne⟩ : ∃ x : ℤ, x^2-2*Y^2=H ∧ U-x≠0 := by
    by_cases hx : U-X=0
    · exact ⟨-X,by rwa [neg_sq],by omega⟩
    exact ⟨X,he,hx⟩
  apply clearEleven (a:=U*x-H) (b:=2*s*Y) ho hne
  linear_combination -2*Y^2*h+(U^2-H)*hx

lemma coreTwo (ho : H%2=1) :
    Two H ↔ ∃ n g : ℕ, H=g^2*n ∧ Squarefree n ∧ IsSquare (2:ZMod n) := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨n,g,hg,_,hn,hr⟩ := extract (a:=x) (b:=y) (d:=-2) ho
      (by decide : (1:ℤ)≠0) (by linarith)
    exact ⟨n,g,hg,hn,by simpa using hr⟩
  rintro ⟨n,g,rfl,hn,hr⟩
  obtain ⟨x,y,h⟩ := twoRoot (Nat.pos_of_ne_zero hn.ne_zero) hr
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

end FourSquareRefinement.Core
