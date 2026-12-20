import Donor
import Export
namespace Cup.Large
open Multiset Finsupp

def mass (L : ℕ) := 15 * 2^(L-4)

structure Resources (w L s F : ℕ) : Prop where
  low : 65536 ≤ w
  tall : 4*L ≤ w
  fits : s < L
  room : 30*w*w ≤ mass L
  groups : 40*w*(15*2^(s-3)) ≤ mass L
  demand : 2*(2*L)*(2*L) + 17 ≤ w/2
  plenty : 3*(F*(2*L)*(2*L)) ≤ 2*(w-1)
  leaf : Rich (2*L) s F
  parent : Rich (2*L-1) s F

lemma tiles {s L} (hs : 3 ≤ s) (hl : s < L) :
    2^(L-1-s) * (15*2^(s-3)) = mass L := by
  unfold mass
  rw [mul_left_comm,← pow_add,show L-1-s+(s-3)=L-4 by omega]

def Balanced (w L : ℕ) : Prop :=
  ∃ n m, IsState w L ⟨n,m,0,0⟩ ∧ 2*(n+m) ≤ 5*n ∧ 2*(n+m) ≤ 5*m

lemma Balanced.rich {w L} (h : Balanced w L) : Rich w L 10 := by
  obtain ⟨n,m,st,hn,hm⟩ := h
  have hw := st.1
  refine rich_of_state st (u := w-1) (by omega) (by omega) ?_ ?_
  · simp only [packets,card_add,card_replicate,count_add,count_replicate_self]; omega
  · rw [Nat.sub_add_cancel (by omega)]
    simp only [packets,card_add,card_replicate,count_add,count_replicate_self]; omega

lemma Balanced.band {w L} (h : Balanced w L) : Band w 3 L := by
  obtain ⟨_,_,st,_⟩ := h
  exact st.band

/-- Symmetric exchange of the two halves. For the export the two populations
will instead be asymmetric, with an additional upper supply. -/
lemma band_step {w L s F} (res : Resources w L s F) : Balanced w L := by
  obtain ⟨hw,_,hl,hh,hg,hd,hf,d0,d1⟩ := res
  have hs := d0.1
  let N := 2^(L-1-s)
  have e : N * (15*2^(s-3)) = mass L := tiles hs hl
  obtain ⟨r,t,i,j,g,eN,_,hr,ht,lr,lt,m0,m1,h0,h1⟩ :=
    layout (N := N) (U := 0) (bonus := 0) (.inl rfl) hs (by omega) hh (by nlinarith only [hg]) (by omega) (by omega) (by omega)
  simp only [obj,if_true,add_zero] at g m0
  obtain ⟨p,pg,hp,pr⟩ := fill (a := 0) d0 (le_refl _) (by omega : 3*(F*(2*L)*(2*L)) ≤ 2*w)
    (by simp) m0 h0 (fun x hx => by have := lr x hx; omega)
  obtain ⟨q,qg,hq,qt⟩ := fill (a := 0) d1 (Nat.sub_le _ _) hf (by simp)
    (by simpa using m1 : j*(15*2^(s-3)) + (0 : Multiset ℕ).sum + t.sum = t.card*(w-1))
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t.card (Nat.sub_le _ _))).trans h1)
    (fun x hx => by have := lt x hx; omega)
  simp only [add_zero] at hp hq pr qt
  let A := supply (2*L) p + supply (2*L-1) q
  let B := loads 0 r + loads 1 t
  let C : Pop := single (w,0) r.card + single (w-1,1) t.card
  have g' : Groups s N (A+B) := by
    rw [add_comm]
    have f := g.add (pg.add qg)
    rw [← add_assoc,eN] at f
    exact f
  have st := g'.real (by omega : s ≤ L-1) hs
  have cr (X Y : Pop) : Cross L (A+X) (B+Y) X (C+Y) :=
    crossTwo (by omega) pr qt hp hq X Y
  have cross : Cross L (A+B) (A+B) C C := by
    have f := cr B A
    rw [add_comm B A] at f
    apply f.trans
    have g2 := (cr C 0).swap
    rw [add_zero,add_zero,add_comm A C] at g2
    exact g2
  have level : St 3 L (C+C) := by
    have he : L-1+1=L := by omega
    have h' : Cross (L-1+1) (A+B) (A+B) C C := he.symm ▸ cross
    simpa [he] using St.level (by omega) st st h'
  have eq : statePop w ⟨r.card+r.card,t.card+t.card,0,0⟩ = C+C := by
    simp only [statePop,stateAL,toPop_cons,toPop_nil,single_zero,add_zero,single_add,C]
    abel
  refine ⟨r.card+r.card,t.card+t.card,⟨le_trans (by decide) hw, by omega, ?_⟩,?_,?_⟩
  · rw [eq]; exact level
  all_goals omega

end Cup.Large
