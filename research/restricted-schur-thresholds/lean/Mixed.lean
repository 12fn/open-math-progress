import Pure
import Steps
import Arith
namespace Schur
open Finset
set_option maxHeartbeats 1200000
variable {a m l s k d X r u n i j t z : ℕ} {b : Bool} {c : ℕ → Bool}
variable {S T : Finset ℕ}

theorem sums (c : ℕ → Bool) (b : Bool) (r : ℕ) :
    total (pool c b r)+total (pool c (!b) r)=C (r+1) := by
  have he : Icc 1 r = block 1 r := by ext i; rw [mem_Icc,inside]; omega
  unfold total
  rw [← sum_union separate,pools,he]
  change total (block 1 r)=_
  rw [btotal,Cs]; omega

theorem join (hd : Disjoint S T) : total (S ∪ T)=total S+total T := sum_union hd

theorem candidates (hs : (pool c (!b) r).card=s) (he : r=l+s) (hj : s+j=l)
    (hX : 2*l < X) (hd : Step c b n r d) (hx : X=r+d)
    (hred : c r=b) (hn : X+j ≤ n) :
    ∃ S, Mono c (!b) S ∧ S.card=l ∧ total S ≤ total (pool c (!b) r)+j*X+C j ∧
      S ⊆ pool c (!b) n := by
  let f := fun i => if c (r+i)=b then X+i else r+i
  have g : ∀ i < j, r < f i ∧ f i ≤ X+i ∧ c (f i) = !b := by
    intro i hi
    unfold f
    split
    next h =>
      rw [show X+i=r+i+d by omega]
      exact ⟨by omega,by omega,hd _ (by omega) (by omega) h⟩
    next h =>
      have hpos : 0 < i := by
        by_contra! he'
        have : i=0 := by omega
        subst i
        simp at h
        contradiction
      exact ⟨by omega,by omega,by cases b <;> simpa using h⟩
  have inj : Set.InjOn f ↑(range j) := by
    intro i hi v hv heq
    have := mem_range.mp hi
    have := mem_range.mp hv
    unfold f at heq
    split at heq <;> split at heq <;> omega
  let F := (range j).image f
  have sub : F ⊆ pool c (!b) n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have := g i hi'
    exact inPool.mpr ⟨by omega,by omega,this.2.2⟩
  have both : pool c (!b) r ∪ F ⊆ pool c (!b) n :=
    union_subset (poolSub (by omega)) sub
  have dis : Disjoint (pool c (!b) r) F := by
    rw [disjoint_left]
    intro x ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (g i (mem_range.mp hi)).1.not_ge (inPool.mp ha).2.1
  have wt : total F ≤ j*X+C j := by
    unfold total F
    rw [sum_image inj]
    have eq : ∑ i ∈ range j, (X+i) = j*X+C j := by
      clear he hj hx hn hX g inj sub both dis F
      induction j with
      | zero => simp [C]
      | succ j ih => rw [sum_range_succ,ih,Cs,add_mul,one_mul]; omega
    rw [← eq]
    exact sum_le_sum fun i hi => (g i (mem_range.mp hi)).2.1
  refine ⟨_,fun x h => poolMono _ (both h),?_,?_,both⟩
  · unfold F; rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_range]; omega
  · rw [join dis]; omega

theorem mixedBound (hk : k=l+m) (hr : r=l+s) (hj : s+j=l) (hj' : 2 ≤ j)
    (hs : 1 ≤ s) (hb : (pool c (!b) r).card=s)
    (ha : a ≤ s+1) (_ha' : 0 < a) (hz : z ≤ l) (hza : z=1 ∨ a=1)
    (hx : X=total (pool c b r)+m*a) :
    total (pool c (!b) r)+j*X+C j+m*z ≤ Y k l s := by
  have low := sumBottom hb (a:=1) (fun x h => (inPool.mp h).1)
  have f : C (s+1) ≤ total (pool c (!b) r) := by rw [Cs]; omega
  have hh : C (r+1) = C (s+1)+l*s+C l+l := by
    rw [Cs,Cs]
    subst r
    linarith only [twice s,twice l,twice (l+s)]
  have eq : X+total (pool c (!b) r)+m*(s+1)=A k l+k*s+C (s+1)+m*a := by
    unfold A
    rw [hx]
    linarith only [hh,sums c b r,hk,congrArg (fun v => v*s) hk]
  have hz' : z+j*a ≤ 1+j*(s+1) := by
    rcases hza with e|e
    · have := Nat.mul_le_mul_left j ha; omega
    · rw [e,mul_one,mul_add,mul_one]
      nlinarith only [hs,hz,hj,hj']
  have hg := Nat.mul_le_mul_left m hz'
  have hh' := Nat.mul_le_mul_left (j-1) f
  have e' := congrArg (fun v => v*C (s+1)) (Nat.sub_add_cancel (show 1 ≤ j by omega))
  have e'' := congrArg (fun v => v*total (pool c (!b) r)) (Nat.sub_add_cancel (show 1 ≤ j by omega))
  have q := congrArg (fun v => j*v) eq
  unfold Y
  rw [show l-s=j by omega,show k-l=m by omega]
  linarith only [hg,hh',e',e'',q]

theorem finishMixed (h : ¬ Hit false k l (N k l) c)
    (hl : 3 ≤ l) (hk : k=l+m) (hm : 1 ≤ m) (large : 7 ≤ l ∨ 4 ≤ m)
    (hs : 1 ≤ s) (hj : s+j=l) (hj' : 2 ≤ j)
    (hr : r=l+s) (hb : (pool c (!b) r).card=s)
    (hz : z ∈ pool c (!b) r) (ht : r < t) (ht' : c t= !b)
    (hv : (pool c (!b) t).card=l)
    (hB : 2*(total (pool c (!b) r)+m*z)+s ≤ s*(2*l+s)+2*m*l)
    (hd : d < A k l+k*s)
    (h1 : Step c b (N k l) t d) (h2 : Step c b (N k l) t (d+1))
    (hy : total (pool c (!b) t)+m*z ≤ Y k l s) (hn : Y k l s ≤ N k l) : False := by
  let y := total (pool c (!b) t)+m*z
  have hzt := poolSub ht.le hz
  have hzt' := (inPool.mp hz).2.1
  have hy' : N k l < y+2*d := yPeriod h poolMono hzt (inPool.mpr ⟨by omega,le_rfl,ht'⟩)
    (by omega) (fun _ hx => (inPool.mp hx).2.1) hv hk h1 h2
  by_cases low : l=3
  · have g : s=1 := by omega
    subst low; subst g
    have := triple (show 7 ≤ k by omega)
    unfold y at hy'
    omega
  have blue : c y=b := by
    rw [← Bool.not_not b]
    exact opposite h (oneRep poolMono hzt hv hk rfl) (hy.trans hn)
  let V := pool c (!b) t \ pool c (!b) r
  have sub : pool c (!b) r ⊆ pool c (!b) t := poolSub ht.le
  have num : V.card=j := by
    unfold V; rw [card_sdiff_of_subset sub]; omega
  have tail := sumTop num (a:=t) (fun x h => (inPool.mp (mem_sdiff.mp h).1).2.1)
  have htY : y+C j ≤ (total (pool c (!b) r)+m*z)+j*t := by
    have he : total V+total (pool c (!b) r)=total (pool c (!b) t) := by
      unfold V total; rw [sum_sdiff sub]
    unfold y; omega
  let H := A k l+k*s-1
  have hH : H+1=A k l+k*s := by unfold H; omega
  obtain ⟨width,lo,hi⟩ := bounds (by omega) hm hs hj' hj hk large hH hB (by omega) htY
  have tc : r+1 ≤ t := by omega
  let M := t-1-r
  have eM : r+M=t-1 := by unfold M; omega
  have eq : pool c b r ∪ Core c b r M = pool c b t := by
    ext x
    rw [mem_union,coreMem,inPool,inPool]
    have ne : c x=b → x ≠ t := by
      intro g he; subst x; rw [g] at ht'; cases b <;> contradiction
    by_cases a : c x=b
    · have := ne a; simp [a]; omega
    · simp [a]
  have sep : Disjoint (pool c b r) (Core c b r M) := by
    rw [disjoint_left]
    exact fun x hx h₁ => (coreMem.mp h₁).1.not_ge (inPool.mp hx).2.1
  have card : (Core c b r M).card+(j-1)=M := by
    have g := congrArg Finset.card eq
    rw [card_union_of_disjoint sep] at g
    have := sizes c b r
    have := sizes c b t
    omega
  have rep : Rep c b k l y := by
    have g := dense (p:=l-2) (m:=m) (t:=y) (by omega) card (by unfold M; omega)
    rw [show l-2+2=l by omega,← hk,show r+(j-1)+1=2*l by omega,
      show r+(M-(j-1))=t-j by omega] at g
    exact g lo hi
  have := opposite h rep (hy.trans hn)
  rw [blue] at this
  cases b <;> contradiction

theorem mixed (h : ¬ Hit false k l (N k l) c)
    (hl : 3 ≤ l) (hk : k=l+m) (hm : 1 ≤ m) (large : 7 ≤ l ∨ 4 ≤ m)
    (hs : 1 ≤ s) (hs' : s < l)
    (hr : r=l+s) (hb : (pool c (!b) r).card=s) (hc : (pool c b r).card=l)
    (hred : c r=b) (hn : Y k l s ≤ N k l) : False := by
  obtain ⟨z,hz,hzl,hz'⟩ := firstSmall hs hr hb (by rw [hred]; cases b <;> decide)
  have hB : 2*(total (pool c (!b) r)+m*z)+s ≤ s*(2*l+s)+2*m*l := by
    have g := sumTop hb (a:=r-1) (by
      intro x hx
      obtain ⟨_,he,hy⟩ := inPool.mp hx
      have : x ≠ r := by rintro rfl; rw [hred] at hy; cases b <;> contradiction
      omega)
    have he := congrArg (fun v => s*v) (Nat.sub_add_cancel (show 1 ≤ r by omega))
    have he' := congrArg (fun v => s*v) hr
    linarith only [g,twice s,he,he',Nat.mul_le_mul_left m hzl]
  obtain ⟨a,ha,hmin⟩ := (pool c b r).exists_min_image id (card_pos.mp (by omega))
  change ∀ x ∈ pool c b r, a ≤ x at hmin
  have hap := (inPool.mp ha).1
  have has : a ≤ s+1 := by
    have sub : pool c b r ⊆ Icc a r :=
      fun x hx => mem_Icc.mpr ⟨hmin _ hx,(inPool.mp hx).2.1⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this; omega
  let X := total (pool c b r)+m*a
  have hi : X ≤ A k l+k*s := by
    have g := sumTop hc (a:=r) (fun _ hx => (inPool.mp hx).2.1)
    unfold X A
    linarith only [g,Nat.mul_le_mul_left m has,twice l,hk,
      congrArg (fun v => v*s) hk,congrArg (fun v => l*v) hr]
  by_cases hj : s+1=l
  · exact loneCase h hl hm hk large hc hr hj ha hmin hi hz hzl hb hB
  let j := l-s
  have he : s+j=l := by unfold j; omega
  have hj' : 2 ≤ j := by omega
  have lo : 2*l < X := by
    have g := sumBottom hc (a:=1) (fun _ hx => (inPool.mp hx).1)
    have := Nat.mul_le_mul_left m hap
    have := largeA hl (show l < k by omega)
    unfold A at this
    unfold X; omega
  have h0 := maxStep h poolMono ha (inPool.mpr ⟨by omega,le_rfl,hred⟩ : r ∈ pool c b r)
    (by omega) (fun _ hx => (inPool.mp hx).2.1) hc hk
  have eq := eraseTotal (inPool.mpr ⟨by omega,le_rfl,hred⟩ : r ∈ pool c b r)
  have hNx : X+j ≤ N k l := by
    have := (largeN hl (show l < k by omega)).2.2
    have := Nat.mul_le_mul_left k (show s ≤ l-1 by omega)
    omega
  obtain ⟨S,sm,sc,st,sub⟩ := candidates hb hr he lo h0 (by unfold X; omega) hred hNx
  obtain ⟨t,_,_,ht',hv,_⟩ := first (b:= !b) (n:=N k l) (show 0 < l by omega)
    (sc ▸ card_le_card sub)
  have ht : r < t := by
    by_contra! h
    have := card_le_card (poolSub (c:=c) (b:= !b) h)
    omega
  have adj : Adj (pool c b r) := by
    by_contra e
    exact hj (alternate hl hr hs' hc e).1
  obtain ⟨d,hd,h1,h2⟩ := consecutive h hl hk hm poolMono ha hmin hc (u:=t)
    (fun _ hx => lt_of_le_of_lt (inPool.mp hx).2.1 ht) adj
  have hza : z=1 ∨ a=1 := by
    by_cases e : c 1=b
    · have := hmin 1 (inPool.mpr ⟨by omega,by omega,e⟩)
      omega
    · exact .inl (hz' (by cases b <;> simpa using e))
  have g := mixedBound hk hr he hj' hs hb has hap hzl hza (X:=X) rfl
  have w := poolLe hv sc sm
  exact finishMixed h hl hk hm large hs he hj' hr hb hz ht ht' hv hB
    (hd.trans_le hi) h1 h2 (by omega) hn
end Schur
