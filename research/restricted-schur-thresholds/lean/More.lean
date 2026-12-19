import Lower
namespace Schur
variable {l k m j s T H B y : ℕ}

theorem nEq (hk : l ≤ k) : N k l+l = k*A k l + C l + A k l := by
  unfold N A; omega

theorem lone (hl : 3 ≤ l) (hm : 1 ≤ m) (he : s+1=l)
    (hk : k=l+m) (hr : 7 ≤ l ∨ 4 ≤ m)
    (hH : H+1=A k l+k*s) (hB : 2*B+s ≤ s*(2*l+s)+2*m*l) :
    B ≤ H ∧ 2*H+B+2*l+1 ≤ N k l := by
  have cc : l*s=2*C l := by
    subst l; rw [Cs]; nlinarith only [twice s]
  have kn := nEq (show l ≤ k by omega)
  have a : 2*A k l=2*k+l*s := by unfold A; omega
  have an : 2*N k l+2*l=k*(2*k+l*s)+l*s+(2*k+l*s) := by
    linarith only [kn,cc,a,congrArg (fun z => k*z) a]
  have p : 4*(2*k+l*s+2*k*s)+2*(s*(2*l+s)+2*m*l)+12*l ≤
      2*(k*(2*k+l*s)+l*s+(2*k+l*s))+2*s+4 := by
    subst k l
    rcases hr with h|h
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ s by omega)
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf; omega
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf; omega
  have f : s*(2*l+s)+2*m*l+2 ≤ (2*k+l*s)+2*k*s+s := by
    subst k l
    ring_nf; omega
  constructor <;> linarith only [an,a,f,p,hH,hB]

theorem triple (hk : 7 ≤ k) : Y k 3 1+2*(A k 3+k*1-1) ≤ N k 3 := by
  unfold Y N A
  have : C 3 = 3 := rfl
  have : C 2 = 1 := rfl
  simp only [show C 3 = 3 from rfl,show 3-1=2 by decide,show 1+1=2 by decide,this]
  have := Nat.sub_add_cancel (show 3 ≤ k by omega)
  have := Nat.sub_add_cancel (show 1 ≤ k+3+k*1 by omega)
  rw [Nat.add_sub_cancel]
  nlinarith

theorem pureBound (hl : 3 ≤ l) (hm : 1 ≤ m) (hk : k=l+m) :
    (m+1)*(2*l)+(l-1)*A k l+C (l-1)+2*(A k l-l) ≤ N k l := by
  have cl := Cs (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at cl
  have cc := twice l
  have hh : l ≤ C l := by nlinarith only [hl,cc]
  have am : A k l = k+C l := rfl
  have g := congrArg (fun z => z*A k l) (Nat.sub_add_cancel (by omega : 1 ≤ l))
  have kn := nEq (show l ≤ k by omega)
  have q := congrArg (fun z => z*A k l) hk
  have d : A k l-l+l=A k l := by omega
  have e := Nat.mul_le_mul_left (m-1) (show 2*l+1 ≤ A k l by omega)
  have f := congrArg (fun z => z*A k l) (Nat.sub_add_cancel hm)
  have f' := congrArg (fun z => z*l) (Nat.sub_add_cancel hm)
  linarith only [g,kn,q,d,e,f,f',am,hk,hh,hm,cl,Nat.sub_add_cancel hm,Nat.sub_add_cancel (show 1 ≤ l by omega)]
end Schur
