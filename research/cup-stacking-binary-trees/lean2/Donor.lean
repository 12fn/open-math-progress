import Design

namespace Cup.Large
open Multiset

/-- One four-layer donor conversion, with many stacks of two consecutive sizes. -/
def Rich (w s F : ℕ) : Prop :=
  3 ≤ s ∧ ∃ (p : Multiset ℕ) (u : ℕ),
    St 3 s (supply w p) ∧ p.sum = 15*2^(s-3) ∧
    (∀ x ∈ p, 0 < x ∧ x ≤ w) ∧ 0 < u ∧ u+1 ≤ w ∧
    p.card ≤ F*p.count u ∧ p.card ≤ F*p.count (u+1)

def packets (w : ℕ) (v : V4) : Multiset ℕ :=
  replicate v.n0 w + replicate v.n1 (w-1) + replicate v.n2 (w-2) + replicate v.n3 (w-3)

lemma packetPop {w : ℕ} (hw : 4 ≤ w) (v : V4) : supply w (packets w v) = statePop w v := by
  unfold packets statePop stateAL
  simp only [supply_add,supply_rep,toPop_cons,toPop_nil,add_zero,tsub_self,
    show w-(w-1)=1 by omega,show w-(w-2)=2 by omega,show w-(w-3)=3 by omega,add_assoc]

lemma rich_of_state {w s F v u} (st : IsState w s v) (hu : 0 < u) (h : u+1 ≤ w)
    (a : (packets w v).card ≤ F * (packets w v).count u)
    (b : (packets w v).card ≤ F * (packets w v).count (u+1)) : Rich w s F := by
  refine ⟨st.2.1,_,_,by rw [packetPop st.1]; exact st.2.2,?_,?_,hu,h,a,b⟩
  · simpa [packets] using st.mass
  intro x hx
  have hw := st.1
  simp only [packets,mem_add,mem_replicate] at hx
  omega

lemma Rich.lift {w s t F} (h : Rich w s F) (he : s ≤ t) : Rich w t F := by
  obtain ⟨hs,p,u,st,hp,bp,hu,hw,a,b⟩ := h
  let n := 2^(t-s)
  refine ⟨by omega,n • p,u,?_,?_,fun x hx => bp x (mem_of_mem_nsmul hx),hu,hw,?_,?_⟩
  · rw [supply_mul]
    simpa [Nat.add_sub_of_le he] using st.lift hs (t-s)
  · rw [sum_nsmul,smul_eq_mul,hp,show t-3=t-s+(s-3) by omega,pow_add]
    unfold n; ring
  · rw [card_nsmul,count_nsmul,mul_left_comm F]; exact Nat.mul_le_mul_left n a
  · rw [card_nsmul,count_nsmul,mul_left_comm F]; exact Nat.mul_le_mul_left n b

/-- Scale the stock to i groups and combine with the upper supply. -/
lemma fill {s F W P w i : ℕ} {r a : Multiset ℕ}
    (don : Rich W s F) (hW : W ≤ P)
    (hf : 3*(F*P*P) ≤ 2*w)
    (ha : ∀ x ∈ a, 0 < x ∧ x ≤ W)
    (hm : i*(15*2^(s-3)) + a.sum + r.sum = r.card*w)
    (hb : 2*(r.card*w) ≤ 3*(i*(15*2^(s-3))))
    (hr : ∀ x ∈ r, x + 2*P*P ≤ w) :
    ∃ p : Multiset ℕ, Groups s i (supply W p) ∧
      (∀ x ∈ p+a, x ≤ W) ∧ Packed w (p+a) r := by
  obtain ⟨_,q,u,st,hq,bq,hu,hw,m1,m2⟩ := don
  let p := i • q
  have sm : p.sum = i*(15*2^(s-3)) := by rw [show p=i • q from rfl,sum_nsmul,smul_eq_mul,hq]
  have bp (x) (hx : x ∈ p+a) : 0 < x ∧ x ≤ W := by
    rcases mem_add.mp hx with h|h
    · exact bq x (mem_of_mem_nsmul h)
    · exact ha x h
  have many (x) (hx : q.card ≤ F * q.count x) : r.card*P ≤ (p+a).count x := by
    have hp : p.sum ≤ p.card*P := by
      simpa using p.sum_le_card_nsmul P (fun y hy => (bq y (mem_of_mem_nsmul hy)).2.trans hW)
    have q1 : p.card ≤ F * p.count x := by
      unfold p
      rw [card_nsmul,count_nsmul,mul_left_comm F]
      exact Nat.mul_le_mul_left _ hx
    have e1 := Nat.mul_le_mul_right P q1
    have e2 := Nat.mul_le_mul_left r.card hf
    have e : 3 * ((r.card*P)*(F*P)) ≤ 3 * (p.count x*(F*P)) := by
      nlinarith only [hp,hb,sm,e1,e2]
    have fp : 0 < F*P := by
      by_contra! h
      have f0 : F = 0 := by by_contra ne; exact (not_le.mpr (Nat.mul_pos (Nat.pos_of_ne_zero ne) (by omega))) h
      rw [f0,zero_mul] at hx
      have z : q=0 := by simpa using hx
      rw [z,sum_zero] at hq
      have : 0 < 15*2^(s-3) := by positivity
      omega
    have := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left e (by decide)) fp
    rw [count_add]; omega
  refine ⟨p,?_,fun x h => (bp x h).2,packetPacking hu (hw.trans hW)
    (fun x h => ⟨(bp x h).1,(bp x h).2.trans hW⟩) hr ?_ (many _ m1) (many _ m2)⟩
  · unfold p; rw [supply_mul]; exact st.groups i
  · rw [sum_add,sm]; exact hm

end Cup.Large
