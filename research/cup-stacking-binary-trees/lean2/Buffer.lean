import Packing
namespace Cup
open Multiset

/-- One reserve per receiver. Moving packets between its two parts
can make any adjustment in [0,P]. -/
def Flexible (P : ℕ) (q : Multiset ℕ) (u v : ℕ) :=
  ∀ e ≤ P, ∃ a b : Multiset ℕ, q = a+b ∧ a.sum=u+e ∧ b.sum+e=v

private lemma flexAux {w P u v : ℕ} {r q : Multiset ℕ} (flex : Flexible P q u v)
    (a b s : Multiset ℕ) (e : ℕ)
    (ha : a.sum = u) (hb : b.sum+e = v)
    (pos : ∀ x ∈ a+b+r.card • q+s, 0 < x ∧ x ≤ P)
    (hr : ∀ x ∈ r, x + (u+v) ≤ w) {x : ℕ} (hx : x + (u+v) ≤ w)
    (hm : (a+b+r.card • q+s).sum + (x ::ₘ r).sum = (x ::ₘ r).card*w) :
    Packed w (a+b+r.card • q+s) (x ::ₘ r) := by
  induction r using Multiset.induction_on generalizing b s e x with
  | empty =>
    rw [sum_cons,sum_zero,card_cons,card_zero] at hm
    simpa using Packed.put (a+b+(0 : ℕ) • q+s) x (by simpa [add_comm] using hm) (Packed.nil (w := w))
  | cons y r ih =>
    rw [forall_mem_cons] at hr
    obtain ⟨p,t,hq,hp,ht⟩ := flex 0 (Nat.zero_le _)
    have sq : q.sum=u+v := by rw [hq,sum_add];omega
    have rest : (y ::ₘ r).sum + (y ::ₘ r).card*(u+v) ≤ (y ::ₘ r).card*w := by
      have h : (y ::ₘ r).sum ≤ (y ::ₘ r).card * (w-(u+v)) := by
        have hy : ∀ z ∈ y ::ₘ r, z ≤ w-(u+v) := by
          rw [forall_mem_cons];exact ⟨by omega,fun z hz => by have := hr.2 z hz;omega⟩
        simpa using (y ::ₘ r).sum_le_card_nsmul _ hy
      have k : (y ::ₘ r).card * (w-(u+v)) + (y ::ₘ r).card*(u+v) = (y ::ₘ r).card*w := by
        rw [← mul_add,Nat.sub_add_cancel (by omega)]
      omega
    let d := w+e-(x+(u+v))
    have ed : d+x+(u+v) = w+e := by unfold d;omega
    have le : d ≤ s.sum := by
      rw [sum_add,sum_add,sum_add,ha,sum_nsmul,smul_eq_mul,sq,sum_cons,
        card_cons x,add_mul,one_mul] at hm
      omega
    obtain ⟨s₁,s₂,es,es₁,es₂⟩ := packetCut (P := P) (p := s)
      (fun z hz => (pos z (by simp [hz])).2) d le
    let f := d-s₁.sum
    obtain ⟨p',t',hq',hp',ht'⟩ := flex f (by unfold f;omega)
    let l := p'+b+s₁
    let z := a+t'+r.card • q+s₂
    have sum : x+l.sum=w := by
      unfold l
      rw [sum_add,sum_add,hp']
      unfold f;omega
    have eq : a+b+(y ::ₘ r).card • q+s = l+z := by
      rw [card_cons,succ_nsmul,es]
      unfold l z
      rw [hq'];ac_rfl
    rw [eq]
    apply Packed.put l x sum
    refine ih t' s₂ f ht' ?_ hr.2 hr.1 ?_
    · intro z' hz
      exact pos z' (by rw [eq];exact mem_add.mpr (.inr hz))
    · rw [eq,sum_add,sum_cons,card_cons,add_mul,one_mul] at hm
      change z.sum+_ = _
      omega

theorem packFlex {w P u v : ℕ} {q p r : Multiset ℕ}
    (flex : Flexible P q u v) (suff : r.card • q ≤ p)
    (pos : ∀ x ∈ p, 0 < x ∧ x ≤ P)
    (hr : ∀ x ∈ r, x + (u+v) ≤ w)
    (hm : p.sum+r.sum=r.card*w) : Packed w p r := by
  obtain ⟨s,es⟩ := Multiset.le_iff_exists_add.mp suff
  induction r using Multiset.induction_on with
  | empty =>
    suffices p=0 by rw [this];exact .nil
    simp at hm
    induction p using Multiset.induction_on with
    | empty => rfl
    | cons x p _ =>
      have := (pos x (mem_cons_self _ _)).1
      rw [sum_cons] at hm;omega
  | cons x r _ =>
    obtain ⟨a,b,hq,ha,hb⟩ := flex 0 (Nat.zero_le _)
    rw [add_zero] at ha
    have eq : p = a+b+r.card • q+s := by
      rw [es,card_cons,succ_nsmul,hq];ac_rfl
    rw [eq] at pos hm ⊢
    rw [forall_mem_cons] at hr
    exact flexAux flex a b s 0 ha hb pos hr.2 hr.1 hm

/-- Take i of n large packets for the first part, and the rest small. -/
lemma pairsFlex (n i l d : ℕ) (hi : i ≤ n) :
    ∃ a b : Multiset ℕ, replicate n l + replicate n (l+d) = a+b ∧
      a.sum=n*l+i*d ∧ b.sum+i*d=n*(l+d) := by
  refine ⟨replicate (n-i) l + replicate i (l+d),replicate i l+replicate (n-i) (l+d),?_,?_,?_⟩
  · rw [add_add_add_comm,← replicate_add,← replicate_add,Nat.sub_add_cancel hi,Nat.add_sub_of_le hi]
  all_goals
    simp only [sum_add,sum_replicate,smul_eq_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right l hi
    have := Nat.mul_le_mul_right (l+d) hi
    simp only [mul_add] at *
    omega

def kit (W k : ℕ) : Multiset ℕ :=
  replicate k (W-3)+replicate k W + (replicate 2 (W-2) + replicate 2 (W-1))

lemma kit_flex {W P k : ℕ} (hw : 4 ≤ W) (hk : P ≤ 3*k+2) :
    Flexible P (kit W k) (k*(W-3)+2*(W-2)) (k*W+2*(W-1)) := by
  intro e he
  obtain ⟨a,b,eq,h1,h2⟩ := pairsFlex k (e/3) (W-3) 3 (by omega)
  obtain ⟨c,d,eq',h3,h4⟩ := pairsFlex 2 (e%3) (W-2) 1 (by omega)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ W)] at eq h2
  rw [show W-2+1=W-1 by omega] at eq' h4
  refine ⟨a+c,b+d,?_,?_,?_⟩
  · unfold kit;rw [eq,eq',add_add_add_comm]
  all_goals rw [sum_add];omega

end Cup
