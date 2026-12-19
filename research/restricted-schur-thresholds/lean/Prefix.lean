import Dense
import More
namespace Schur
open Finset
variable {a p m l s k d t X r u n i j : ℕ} {b : Bool} {c : ℕ → Bool}
variable {S T : Finset ℕ}

def block (a p : ℕ) := Ico a (a+p)
theorem inside : i ∈ block a p ↔ a ≤ i ∧ i < a+p := mem_Ico
@[simp] theorem bcard : (block a p).card = p := by unfold block; rw [Nat.card_Ico]; omega
theorem btotal : total (block a p) = p*a+C p := by
  induction p with
  | zero => simp [block,total,C]
  | succ p ih =>
    have he : block a (p+1) = insert (a+p) (block a p) := by
      ext i; rw [inside,mem_insert,inside]; omega
    have hn : a+p ∉ block a p := by rw [inside]; omega
    unfold total at *
    rw [he,sum_insert hn,ih,Cs,add_mul,one_mul]; omega

theorem eraseTotal (hx : a ∈ S) : total (S.erase a)+a = total S :=
  sum_erase_add S id hx

theorem eraseMono (hm : Mono c b S) (a : ℕ) : Mono c b (S.erase a) :=
  fun _ h => hm _ (mem_of_mem_erase h)

theorem maxStep (h : ¬ Hit false k l n c) (hm : Mono c b S) (ha : a ∈ S)
    (ht : t ∈ S) (hlt : a < t) (hb : ∀ x ∈ S, x ≤ t) (hs : S.card = l) (hk : k=l+m) :
    Step c b n t (total (S.erase t)+m*a) := by
  apply mkStep h (eraseMono hm t) (mem_erase.mpr ⟨hlt.ne,ha⟩) _ hk _ rfl
  · rw [card_erase_of_mem ht]; have := card_pos.mpr ⟨t,ht⟩; omega
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact lt_of_le_of_ne (hb _ hx) hne

theorem oneMore (h : ¬ Hit false k l n c) (hm : Mono c b S)
    (ha : a ∈ S) (ha' : a+1 ∈ S)
    (hs : S.card+1=l) (hk : k=l+m) (hm' : 1 ≤ m)
    (hu : ∀ x ∈ S, x < u) :
    Step c b n u (total S+m*a+1) := by
  intro t ht ht' hv
  have he : t ∉ S := fun g => (hu t g).not_ge ht
  have ha0 := hu _ ha
  apply opposite h _ ht'
  apply twoRep (i:=m-1) (m:=1) (S:=insert t S) _ (mem_insert_of_mem ha)
    (mem_insert_of_mem ha') _ (by omega)
  · unfold total; rw [sum_insert he,one_mul]
    have g := congrArg (fun z => z*a) (Nat.sub_add_cancel hm')
    linarith
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by omega,hv⟩
    · exact hm _ hx
  · rwa [card_insert_of_notMem he]

theorem yPeriod (h : ¬ Hit false k l n c) (hm : Mono c (!b) S) (ha : a ∈ S)
    (ht : t ∈ S) (hlt : a < t) (hb : ∀ x ∈ S, x ≤ t) (hs : S.card = l) (hk : k=l+m)
    (h1 : Step c b n t d) (h2 : Step c b n t (d+1)) :
    n < total S+m*a+2*d := by
  have := pOne h1 h2 (maxStep h hm ha ht hlt hb hs hk)
  have := eraseTotal ht
  omega

theorem poolLe (hc : (pool c b t).card = l) (hs : S.card = l) (hm : Mono c b S) :
    total (pool c b t) ≤ total S := by
  let V := pool c b t
  have eq : (V \ S).card = (S \ V).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    change V.card = l at hc
    omega
  have g : total (V \ S) ≤ (V \ S).card*t :=
    (Nat.le_add_right _ (C _)).trans (sumTop rfl (fun x h => (inPool.mp (mem_sdiff.mp h).1).2.1))
  have f : (S \ V).card*t ≤ total (S \ V) := by
    apply (Nat.le_add_right _ (C _)).trans (sumBottom rfl _)
    intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    have h' := hm _ h
    exact le_of_not_gt (fun e => hn (inPool.mpr ⟨h'.1,e.le,h'.2⟩))
  have e1 : total (V \ S)+total (V ∩ S)=total V := by
    unfold total; rw [← sum_union (by rw [disjoint_left]; intro i h g; exact (mem_sdiff.mp h).2 (mem_inter.mp g).2)]
    congr 1; ext x; simp; tauto
  have e2 : total (S \ V)+total (V ∩ S)=total S := by
    unfold total; rw [← sum_union (by rw [disjoint_left]; intro i h g; exact (mem_sdiff.mp h).2 (mem_inter.mp g).1)]
    congr 1; ext x; simp; tauto
  rw [eq] at g
  change total V ≤ _
  omega

theorem start (hl : 3 ≤ l) (c : ℕ → Bool) :
    ∃ b r s, (pool c b r).card=l ∧ c r=b ∧ (pool c (!b) r).card=s ∧ r=l+s ∧ s<l := by
  let n := 2*l-1
  have ex : ∃ b, l ≤ (pool c b n).card := by
    have := sizes c true n
    by_cases h : l ≤ (pool c true n).card
    · exact ⟨_,h⟩
    · exact ⟨!true,by unfold n at *; omega⟩
  obtain ⟨b,hb⟩ := ex
  obtain ⟨r,_,hr,hc,hp,_⟩ := first (by omega : 0 < l) hb
  have := sizes c b r
  exact ⟨b,r,_,hp,hc,rfl,by omega,by unfold n at *; omega⟩

theorem firstSmall (hs : 0 < s) (he : r=l+s) (hb : (pool c b r).card=s) (hr : c r ≠ b) :
    ∃ z ∈ pool c b r, z ≤ l ∧ (c 1=b → z=1) := by
  by_cases hc : c 1=b
  · have h : (pool c b r).card ≤ r := by have := sizes c b r; omega
    have : 1 ≤ l := by
      by_contra! hn
      have hnr : r ∈ pool c (!b) r := inPool.mpr ⟨by omega,le_rfl,by cases b <;> simp_all⟩
      have := card_pos.mpr ⟨_,hnr⟩
      have := sizes c b r
      omega
    exact ⟨1,inPool.mpr ⟨by omega,by omega,hc⟩,this,by simp⟩
  by_contra no
  have g : pool c b r ⊆ Ioo l r := by
    intro x hx
    obtain ⟨_,hle,hc'⟩ := inPool.mp hx
    have : x ≠ r := by rintro rfl; contradiction
    have : ¬x ≤ l := fun h => no ⟨x,hx,h,fun e => (hc e).elim⟩
    rw [mem_Ioo]; omega
  have := card_le_card g
  rw [Nat.card_Ioo] at this
  omega
end Schur
