import Allocation
import Assembly

/-! A verifier for explicit batch allocations as in grind3/packing.py.
All packing choices, divisions and bias searches are external. -/

namespace Cup.Rows
open Multiset Finsupp Large

def Source (W : ℕ) (v : Vec) (p : Multiset ℕ) :=
  vec p = v ∧ ∀ x ∈ p, 0 < x ∧ x ≤ W

def Donors (W s n : ℕ) (v : Vec) :=
  ∃ p, Source W v p ∧ Groups s n (supply W p)

def Stock (W s : ℕ) (v : Vec) :=
  ∃ p, Source W v p ∧ St 3 s (supply W p)

def described (W : ℕ) (v : V4) :=
  plus (plus (plus (tag v.n0 W) (tag v.n1 (W-1))) (tag v.n2 (W-2))) (tag v.n3 (W-3))

theorem stock {W s y} (st : IsState W s y) (v) (hv : described W y = v) : Stock W s v := by
  refine ⟨packets W y,⟨?_,?_⟩,?_⟩
  · rw [← hv];simp only [packets,described,vec_add,vec_rep]
  · intro x hx
    have e := st.1
    simp only [packets,mem_add,mem_replicate] at hx;omega
  · rw [packetPop st.1];exact st.2.2

lemma Source.smul {W v p} (h : Source W v p) (n : ℕ) : Source W (mul n v) (n • p) := by
  exact ⟨by rw [vec_mul,h.1],fun x hx => h.2 _ (mem_of_mem_nsmul hx)⟩

lemma Source.add {W u v p q} (a : Source W u p) (b : Source W v q) :
    Source W (plus u v) (p+q) :=
  ⟨by rw [vec_add,a.1,b.1],fun x hx => (mem_add.mp hx).elim (a.2 _) (b.2 _)⟩

theorem blend {W s u v} (a : Stock W s u) (b : Stock W s v) (i j : ℕ) :
    Donors W s (i+j) (plus (mul i u) (mul j v)) := by
  obtain ⟨p,ha,sa⟩ := a
  obtain ⟨q,hb,sb⟩ := b
  refine ⟨_,(ha.smul i).add (hb.smul j),?_⟩
  rw [supply_add,supply_mul,supply_mul]
  exact (sa.groups i).add (sb.groups j)

structure Record where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  leaves : List ℕ
  parents : List ℕ

def valid (w m s z i j : ℕ) (d e u : Vec) (r : Record) :=
  decide (3 ≤ s) && decide (s ≤ m) && decide (2 ≤ w) &&
  r.a+r.b+r.x+r.y == z*2^(s-3) && z+i+j == 2^(m-s) &&
  check w (plus d u) (plus (plus (tag r.a 15) (tag r.x 6)) (tag r.y 7)) r.leaves &&
  check (w-1) e (plus (plus (tag r.b 15) (tag r.x 9)) (tag r.y 8)) r.parents

def Half (w m s z : ℕ) (p : Multiset ℕ) :=
  ∃ R D S, Groups s z R ∧ Groups s (2^(m-s)-z) D ∧ z ≤ 2^(m-s) ∧
    (∀ A B, Cross (m+1) (D+supply (2*(m+1)) p + A) (R+B) A (S+B)) ∧ Finished w S

theorem valid_sound {w m s z i j d e u p r}
    (a : Donors (2*(m+1)) s i d) (b : Donors (2*(m+1)-1) s j e)
    (hu : Source (2*(m+1)) u p) (h : valid w m s z i j d e u r = true) :
    Half w m s z p := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs,_⟩,hw⟩,eq⟩,en⟩,c⟩,f⟩ := h
  obtain ⟨q,hq,gq⟩ := a
  obtain ⟨t,ht,gt⟩ := b
  have p0 : Packed w (q+p) (recv0 r.a r.x r.y) := by
    apply check_sound (zs := r.leaves)
    simpa only [recv0,vec_add,vec_rep,hq.1,hu.1] using c
  have p1 : Packed (w-1) t (recv1 r.b r.x r.y) := by
    apply check_sound (zs := r.parents)
    simpa only [recv1,vec_add,vec_rep,ht.1] using f
  have gr := receivers r.a r.b r.x r.y
  rw [eq] at gr
  refine ⟨_,supply (2*(m+1)) q + supply (2*(m+1)-1) t,
    single (w,0) (recv0 r.a r.x r.y).card+single (w-1,1) (recv1 r.b r.x r.y).card,
    Groups.batch hs gr,?_,by omega,?_,?_⟩
  · rw [show 2^(m-s)-z=i+j by omega];exact gq.add gt
  · intro A B
    have hc := crossTwo (L := m+1) (by omega) p0 p1
      (fun x hx => ((hq.add hu).2 x hx).2) (fun x hx => (ht.2 x hx).2) A B
    rw [supply_add,add_right_comm (supply _ q)] at hc
    exact hc
  · rintro ⟨a,b⟩
    simp only [Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq]
    split_ifs <;> omega

lemma combine {w m s z p q} (hs : 3 ≤ s) (hm : s ≤ m)
    (h : Half w m s z q) (k : Half w m s z p) :
    ∃ A B S T, St 3 m A ∧ St 3 m B ∧
      Cross (m+1) (A+supply (2*(m+1)) p) (B+supply (2*(m+1)) q) S T ∧
      Finished w S ∧ Finished w T := by
  obtain ⟨r,d,S,gr,gd,hz,ps,fs⟩ := h
  obtain ⟨t,e,T,gt,ge,_,pt,ft⟩ := k
  have g1 := gr.add ge
  have g2 := gt.add gd
  rw [Nat.add_sub_of_le hz] at g1 g2
  refine ⟨_,_,_,_,g1.real hm hs,g2.real hm hs,?_,fs,ft⟩
  rw [add_assoc r,add_comm r,add_assoc t]
  apply (pt r _).trans
  rw [add_comm T]
  simpa only [add_zero] using (ps T 0).swap

def Upper (m : ℕ) (a b : Vec) : Prop :=
  ∃ p q, Source (2*(m+1)) a p ∧ Source (2*(m+1)) b q ∧ Prepared 1 m 0 p q

lemma geometry {w m s z i j d e u r} (h : valid w m s z i j d e u r = true) :
    3 ≤ s ∧ s ≤ m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1

theorem xRow {m c s z a b i j d e i' j' d' e'}
    (up : Upper m a b)
    (f : Donors (2*(m+1)) s i d) (g : Donors (2*(m+1)-1) s j e)
    (f' : Donors (2*(m+1)) s i' d') (g' : Donors (2*(m+1)-1) s j' e')
    (r t : Record)
    (h : valid (m+1+c) m s z i j d e b r && valid (m+1+c) m s z i' j' d' e' a t &&
      decide (1 < c)) : ZP (m+1) 1 c := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,q,ha,hb,pro⟩ := up
  obtain ⟨hs,hm⟩ := geometry h.1.1
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs hm
    (valid_sound f g hb h.1.1) (valid_sound f' g' ha h.1.2)
  obtain ⟨x,y,rr,px,py⟩ := pro _ _ hA hB
  obtain ⟨x',y',rd,hx,hy,_⟩ := hc.real x y px py
  have er := rd.erase [] rfl
  rw [erase_glue,erase_glue] at er
  rw [show segment 0 0 = 0 by funext p; simp [segment],zero_add] at rr
  apply Harvest.plus
  refine ⟨h.2,glue 0 x' y',S+T,rr.trans' (er.below 1),?_,hS.add hT⟩
  rw [pop_pair,hx,hy,zero_add]

theorem bRow {w m s z i j d e}
    (f : Donors (2*(m+1)) s i d) (g : Donors (2*(m+1)-1) s j e)
    (r : Record) (h : valid w m s z i j d e nil r = true) :
    Band w 3 (m+1) := by
  obtain ⟨hs,hm⟩ := geometry h
  have base : Source (2*(m+1)) nil 0 := ⟨vec_zero,by simp⟩
  have a := valid_sound f g base h
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs hm a a
  simp only [supply_nil,add_zero] at hc
  exact ⟨by omega,_,St.level (by omega) hA hB hc,fun t ht => ((hS.add hT) t ht).1⟩

end Cup.Rows
