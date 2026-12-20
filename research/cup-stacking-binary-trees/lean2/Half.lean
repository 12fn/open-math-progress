import Prepare
import Core
namespace Cup.Large
open Multiset Finsupp

def Finished (w : ℕ) (S : Pop) := ∀ t, S t ≠ 0 → t.1+t.2 = w ∧ t.2 ≤ 1

/-- R are the receivers in one half, D the donors needed in the opposite half.
The path adds n cups, giving R'. -/
def Plan (w m s l n bonus : ℕ) (u : Multiset ℕ) (R R' D S : Pop) : Prop :=
  let z := reserved (2^(m+1)) w (2^(s-3))
  Groups s z (R + obj bonus 0) ∧ Groups s (2^(m-s)-z) D ∧ z ≤ 2^(m-s) ∧
  (n=0 → R=R') ∧
  (∀ (a b : Config) (E : Pop), pop m m b = R + E →
    ∃ b', Reach (m+1+l) (segment 0 n + side l a b) (side l a b') ∧ pop m m b' = R'+E) ∧
  (∀ X Y, Cross (m+1) (D + supply (2*(m+1)) u + X) (R' + Y) X (S+Y)) ∧ Finished w S

theorem designHalf {w m l s n bonus} {u : Multiset ℕ}
    (allow : Allowed bonus)
    (res : Core w (m+1) s) (hm : 4 ≤ m)
    (hl : l+1+(m+1) ≤ w) (hn : n=0 ∨ (m+1 ≤ l ∧ n=l+1))
    (ha : 2^(m-4+1) ≤ u.sum+n+1) (hb : u.sum+n ≤ 2^(m-4+1)+l)
    (hu : ∀ x ∈ u, 0 < x ∧ x ≤ 2*(m+1)) :
    ∃ R R' D S, Plan w m s l n bonus u R R' D S := by
  obtain ⟨hw,hs,hs',hh,hg,hd,d0,d1⟩ := res
  let H := 2^(m+1)
  have bb : bonus ≤ 8 := by unfold Allowed at allow; omega
  have big : 16 ≤ 2^(m-4+1) ∨ bonus = 0 := by
    by_cases e : 7 ≤ m
    · exact .inl (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ m-4+1 by omega))
    · exfalso
      have h : 2^(m+1-4) ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
      unfold mass at hh; nlinarith only [hh,h,hw]
  let U := u.sum+n-bonus
  let N := 2^(m-s)
  let Q := 15*2^(s-3)
  have mt : mass (m+1) = 15*2^(m-4+1) := by
    unfold mass; rw [show m+1-4=m-4+1 by omega]
  have ht : H = 16*2^(m-4+1) := by
    unfold H; rw [show m+1=4+(m-4+1) by omega,pow_add];rfl
  have e : N*Q = mass (m+1) := tiles hs hs'
  have wh : 2500*w ≤ 30*w*w := by nlinarith
  have cap : 10*U ≤ H := by unfold U;omega
  have room : 30*w*w ≤ H := by omega
  have grp : 30*w*Q ≤ H := by unfold Q;omega
  have up : H ≤ N*Q+U+w := by unfold U;omega
  have dn : N*Q+U ≤ H+w := by unfold U;omega
  have kn : 20*w ≤ number H w := (rounding hw room grp up dn).1
  obtain ⟨r,t,i,j,g,eN,_,hr,ht',lr,lt,m0,m1,h0,h1⟩ := layout allow hs hw room grp up dn cap
  have ch : ∃ r', Credit l m 0 n r r' ∧ (n=0 → r=r') ∧ r'.card=r.card ∧ r'.sum=r.sum+n ∧
      ∀ x ∈ r', x ≤ w/2+16 := by
    rcases hn with rfl|⟨h,rfl⟩
    · exact ⟨_,Credit.nil _ _ _ _,fun _ => rfl,rfl,rfl,fun x hx => (lr x hx).trans (by omega)⟩
    · have size : 3*(m+1) ≤ w/2 := by nlinarith
      obtain ⟨r',cr,cr1,cr2,br⟩ := charge h hl size (by omega) lr
      exact ⟨r',cr,by simp,cr1,cr2,br⟩
  obtain ⟨r',cr,ce,c1,c2,br⟩ := ch
  obtain ⟨p,pg,hp,pr⟩ := d0 (a := u) (i := i) (r := r') hu
    (by rw [c1,c2];unfold U at m0;omega)
    (by rw [c1];exact h0) (fun x hx => by have := br x hx;omega)
  obtain ⟨q,qg,hq,qt⟩ := d1 (a := 0) (by simp)
    (by simpa using m1 : j*(15*2^(s-3)) + (0 : Multiset ℕ).sum + t.sum = t.card*(w-1))
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t.card (Nat.sub_le _ _))).trans h1)
    (fun x hx => by have := lt x hx; omega)
  simp only [add_zero] at hq qt
  refine ⟨_,loads 0 r'+loads 1 t,supply (2*(m+1)) p+supply (2*(m+1)-1) q,
    single (w,0) r'.card+single (w-1,1) t.card,g,?_,?_,?_,?_,?_,?_⟩
  · unfold N at eN
    rw [show 2^(m-s)-reserved H w (2^(s-3))=i+j by omega]
    exact pg.add qg
  · unfold N H at eN;omega
  · intro en; rw [ce en]
  · intro a b E he
    rw [add_assoc] at he
    rw [add_assoc (loads _ _)]
    exact cr a b _ he
  · intro X Y
    have rch := crossTwo (L := m+1) (by omega) pr qt hp hq X Y
    rw [supply_add,add_right_comm (supply _ p)] at rch
    exact rch
  · rintro ⟨a,b⟩
    simp only [Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq]
    split_ifs <;> omega

end Cup.Large
