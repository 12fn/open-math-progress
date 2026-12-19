import Lower
namespace Schur
set_option maxHeartbeats 4000000

def Poly (x y m : ℕ) : Prop :=
  let s := x+1
  let j := y+2
  let l := s+j
  let k := l+m
  let c := l*(x+j)
  let f := j*(y+1)
  let a := 2*k+c
  let b := s*(2*l+x)+2*m*l
  let d := a+2*k*s
  let g := k*a+c+a+6
  let r := 2*l+2*d
  r+b+j*(2*(1+l+s)+4*(y+1+(x+y+1))+5+(y+1)) ≤ g+f ∧
  r+4*k*l+c ≤ g ∧
  (s+m)*(r+b)+j*(2*k*j+c+b) ≤ (s+m)*(g+f)+j*f


theorem polynomial {x y m : ℕ} (hm : 1 ≤ m)
    (hr : 4 ≤ x+y ∨ 1 ≤ x+y ∧ 4 ≤ m) : Poly x y m := by
  have cover :
      (∃ u v w, x=u ∧ y=v+4 ∧ m=w+1) ∨
      (∃ u v w, x=u+1 ∧ y=v+3 ∧ m=w+1) ∨
      (∃ u v w, x=u+2 ∧ y=v+2 ∧ m=w+1) ∨
      (∃ u v w, x=u+3 ∧ y=v+1 ∧ m=w+1) ∨
      (∃ u v w, x=u+4 ∧ y=v ∧ m=w+1) ∨
      (∃ u v w, x=u ∧ y=v+1 ∧ m=w+4) ∨
      (∃ u v w, x=u+1 ∧ y=v ∧ m=w+4) := by
    rcases hr with h|h
    · by_cases g : 4 ≤ y
      · exact .inl ⟨x,y-4,m-1,by omega⟩
      right
      by_cases g : 3 ≤ y
      · exact .inl ⟨x-1,y-3,m-1,by omega⟩
      right
      by_cases g : 2 ≤ y
      · exact .inl ⟨x-2,y-2,m-1,by omega⟩
      right
      by_cases g : 1 ≤ y
      · exact .inl ⟨x-3,y-1,m-1,by omega⟩
      exact .inr (.inl ⟨x-4,y,m-1,by omega⟩)
    · right;right;right;right;right
      by_cases g : 1 ≤ y
      · exact .inl ⟨x,y-1,m-4,by omega⟩
      exact .inr ⟨x-1,y,m-4,by omega⟩
  rcases cover with ⟨u,v,w,rfl,rfl,rfl⟩|⟨u,v,w,rfl,rfl,rfl⟩|⟨u,v,w,rfl,rfl,rfl⟩|
    ⟨u,v,w,rfl,rfl,rfl⟩|⟨u,v,w,rfl,rfl,rfl⟩|⟨u,v,w,rfl,rfl,rfl⟩|⟨u,v,w,rfl,rfl,rfl⟩
  all_goals
    unfold Poly
    dsimp
    refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega

variable {l k m j s T H B y : ℕ}

theorem bounds (hl : 4 ≤ l) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hj : 2 ≤ j) (he : s+j=l) (hk : k=l+m) (hr : 7 ≤ l ∨ 4 ≤ m)
    (hH : H+1=A k l+k*s) (hB : 2*B+s ≤ s*(2*l+s)+2*m*l)
    (hy : N k l < y+2*H) (ht : y+C j ≤ B+j*T) :
    2*(T-1-(l+s)) ≥ 4*(j-1+(l-2))+5+(j-1) ∧
    k*(2*l)+C l ≤ y ∧ y+C l ≤ k*(T-j) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj
  have hp := polynomial (x:=x) (y:=v) hm (by omega)
  unfold Poly at hp
  dsimp only at hp
  rw [show x+1=s by omega,show v+2=j by omega,he,← hk,show v+1=j-1 by omega,
      show x+v+1=l-2 by omega] at hp
  have cl : l*(x+j)=2*C l := by
    have h : l=x+j+1 := by omega
    nlinarith [twice l]
  have cj : j*(j-1)=2*C j := by
    have := congrArg (fun z => j*z) (Nat.sub_add_cancel (by omega : 1 ≤ j))
    nlinarith [twice j]
  have ag : k*(2*k+2*C l)+2*C l+(2*k+2*C l)+6+4*H =
      2*N k l+2+ (2*l+2*(2*k+2*C l+2*k*s)) := by
    unfold A at hH
    unfold N A
    have : k+C l-l+l=k+C l := by omega
    nlinarith
  rw [cl,cj] at hp
  have bz : 2*B ≤ s*(2*l+x)+2*m*l := by nlinarith
  obtain ⟨h1,h2,h3⟩ := hp
  have hM : 2*(1+l+s)+4*(j-1+(l-2))+5+(j-1) ≤ 2*T := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j)
    linarith only [h1,bz,ag,hy,ht]
  refine ⟨by omega,by linarith only [h2,ag,hy],?_⟩
  have hT : j ≤ T := by omega
  have hg := Nat.mul_le_mul_left (s+m) (show 2*N k l+2 ≤ 2*y+4*H by omega)
  have ha := congrArg (fun z => (s+m)*z) ag
  have hb := Nat.mul_le_mul_left (s+m+j) bz
  have hf := Nat.mul_le_mul_left (s+m) ht
  have h4 : j*(2*k*j+2*C l+2*B) ≤ (s+m)*(2*(j*T))+j*(2*C j) := by
    linarith only [h3,ha,hg,hb,hf]
  have h5 : k*j+C l+B ≤ (s+m)*T+C j := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j)
    linarith only [h4]
  have ht' := congrArg (fun z => k*z) (Nat.sub_add_cancel hT)
  have hv' : s+m+j=k := by omega
  have hq := congrArg (fun z => z*T) hv'
  linarith only [ht,ht',h5,hq]
end Schur
