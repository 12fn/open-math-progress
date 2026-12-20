import Plates

namespace Cup.Rows
open Large Multiset Finsupp

/-- Arbitrary initial loads supplied by verified groups of T₇ plays. -/
def fits (w m s z g i j : ℕ) (v t d e u : Vec) (r : List ℕ × List ℕ) :=
  decide (7 ≤ s) && decide (s ≤ m) && decide (2 ≤ w) &&
  g == z*2^(s-7) && z+i+j == 2^(m-s) &&
  check w (plus d u) v r.1 && check (w-1) e t r.2

theorem fits_sound {w m s z g i j v t d e u p r}
    (tiles : Tiles g v t) (a : Donors (2*(m+1)) s i d) (b : Donors (2*(m+1)-1) s j e)
    (hu : Source (2*(m+1)) u p) (h : fits w m s z g i j v t d e u r = true) :
    Half w m s z p ∧ 3 ≤ s ∧ s ≤ m := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs,hm⟩,hw⟩,eq⟩,en⟩,c⟩,f⟩ := h
  obtain ⟨q,hq,gq⟩ := a
  obtain ⟨l,ht,gt⟩ := b
  obtain ⟨x,y,rfl,rfl,gr⟩ := tiles
  have p0 : Packed w (q+p) x := by
    apply check_sound (zs := r.1)
    simpa only [vec_add,hq.1,hu.1] using c
  have p1 : Packed (w-1) l y := by
    apply check_sound (zs := r.2)
    simpa only [ht.1] using f
  rw [eq] at gr
  refine ⟨⟨_,supply (2*(m+1)) q + supply (2*(m+1)-1) l,
    single (w,0) x.card+single (w-1,1) y.card,
    groupTiles hs gr,?_,by omega,?_,?_⟩,by omega,hm⟩
  · rw [show 2^(m-s)-z=i+j by omega];exact gq.add gt
  · intro A B
    have hc := crossTwo (L := m+1) (by omega) p0 p1
      (fun x hx => ((hq.add hu).2 x hx).2) (fun x hx => (ht.2 x hx).2) A B
    rw [supply_add,add_right_comm (supply _ q)] at hc
    exact hc
  · rintro ⟨a,b⟩
    simp only [Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq]
    split_ifs <;> omega

theorem flexX {m c s z a b i j d e i' j' d' e' g v t g' v' t'}
    (up : Upper m a b)
    (l : Tiles g v t) (f : Donors (2*(m+1)) s i d) (k : Donors (2*(m+1)-1) s j e)
    (l' : Tiles g' v' t') (f' : Donors (2*(m+1)) s i' d') (k' : Donors (2*(m+1)-1) s j' e')
    (r r' : List ℕ × List ℕ)
    (h : fits (m+1+c) m s z g i j v t d e b r &&
      fits (m+1+c) m s z g' i' j' v' t' d' e' a r' && decide (1 < c)) :
    ZP (m+1) 1 c := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,q,ha,hb,pro⟩ := up
  obtain ⟨hp,hs,hm⟩ := fits_sound l f k hb h.1.1
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs hm hp (fits_sound l' f' k' ha h.1.2).1
  obtain ⟨x,y,rr,px,py⟩ := pro _ _ hA hB
  obtain ⟨x',y',rd,hx,hy,_⟩ := hc.real x y px py
  have er := rd.erase [] rfl
  rw [erase_glue,erase_glue] at er
  rw [show segment 0 0 = 0 by funext p; simp [segment],zero_add] at rr
  apply Harvest.plus
  refine ⟨h.2,glue 0 x' y',S+T,rr.trans' (er.below 1),?_,hS.add hT⟩
  rw [pop_pair,hx,hy,zero_add]

theorem flexB {w m s z g v t i j d e}
    (l : Tiles g v t) (f : Donors (2*(m+1)) s i d) (k : Donors (2*(m+1)-1) s j e)
    (r : List ℕ × List ℕ) (h : fits w m s z g i j v t d e nil r = true) :
    Band w 3 (m+1) := by
  have base : Source (2*(m+1)) nil 0 := ⟨vec_zero,by simp⟩
  obtain ⟨a,hs,hm⟩ := fits_sound l f k base h
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs hm a a
  simp only [supply_nil,add_zero] at hc
  exact ⟨by omega,_,St.level (by omega) hA hB hc,fun t ht => ((hS.add hT) t ht).1⟩

theorem flexS {w m s z g v t i j d e a} (cap : Cap m a)
    (l : Tiles g v t) (f : Donors (2*(m+1)) s i d) (k : Donors (2*(m+1)-1) s j e)
    (r : List ℕ × List ℕ) (h : fits w m s z g i j v t d e a r && decide (6 ≤ m)) :
    Band w 6 (m+1) := by
  obtain ⟨p,hp,ho⟩ := cap
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,hs,hm⟩ := fits_sound l f k hp h.1
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs hm a a
  exact ⟨by omega,_,St.level h.2 (ho A hA) (ho B hB) hc,fun t ht => ((hS.add hT) t ht).1⟩

end Cup.Rows
