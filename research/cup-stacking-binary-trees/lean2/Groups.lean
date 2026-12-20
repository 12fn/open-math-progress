import Exchange
namespace Cup
open Multiset Finsupp

/-- The aggregate population from n independent four-layer conversions at level s. -/
def Groups (s n : ℕ) (X : Pop) : Prop :=
  ∃ ws : List (ℕ × Pop), (∀ w ∈ ws, St 3 s w.2) ∧ (ws.map Prod.fst).sum = n ∧ wsum ws = X

lemma Groups.nil (s) : Groups s 0 0 := ⟨[],by simp,by simp,by simp [wsum]⟩
lemma St.groups {s X} (h : St 3 s X) (n : ℕ) : Groups s n (n • X) :=
  ⟨[(n,X)],by simpa,by simp,by simp [wsum]⟩

lemma Groups.add {s a b X Y} (h : Groups s a X) (g : Groups s b Y) :
    Groups s (a+b) (X+Y) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := g
  exact ⟨p++q,fun w hw => (List.mem_append.mp hw).elim (hp w) (hq w), by simp, by simp [wsum]⟩

lemma Groups.real {s l X} (hl : s ≤ l) (hs : 3 ≤ s) (g : Groups s (2^(l-s)) X) :
    St 3 l X := by
  obtain ⟨ws,h,hsum,rfl⟩ := g
  simpa [Nat.add_sub_of_le hl] using St.mix hs (l-s) ws h hsum

lemma Groups.batch {s n X} (hs : 3 ≤ s) (g : Groups 3 (n * 2^(s-3)) X) :
    Groups s n X := by
  induction n generalizing X with
  | zero =>
    obtain ⟨ws,_,he,rfl⟩ := g
    rw [wsum_eq_zero ws (by simpa using he)]
    exact .nil _
  | succ n ih =>
    obtain ⟨ws,h,he,rfl⟩ := g
    rw [Nat.succ_mul] at he
    obtain ⟨p,q,hp,hq,e,sp,sq⟩ := wsum_split (St 3 3) ws _ _ he h
    have a := ih ⟨p,sp,hp,rfl⟩
    have b : St 3 s (wsum q) := Groups.real hs le_rfl ⟨q,sq,hq,rfl⟩
    rw [e]
    exact a.add (by simpa using b.groups 1)

def blockCheck (mv : List (V × V)) (al : AL) : Bool :=
  match CT.run (CT.full 3) mv with
  | Option.some t => eqPop (t.popL 3) al
  | Option.none => false

lemma block_ok (mv al) (h : blockCheck mv al = true) : St 3 3 (toPop al) := by
  unfold blockCheck at h
  split at h
  · rename_i t he
    obtain ⟨hf,r⟩ := CT.run_sound (CT.full_Full 3) he
    rw [CT.full_get] at r
    exact ⟨_,r,fun _ h => by omega,(CT.popL_sound 3 3 t hf le_rfl).symm.trans (eqPop_sound h)⟩
  · contradiction
lemma block0 : St 3 3 (single (15,0) 1) := by
  simpa only [toPop_cons,toPop_nil,add_zero] using
    block_ok [([],[false]), ([false],[true]), ([true],[false,false]), ([true,false],[true,false,false]), ([false,false,false],[false,false]), ([false,false],[true,true,false]), ([false,true,false],[false,true]), ([false,true,true],[false,true]), ([false,true],[false,false,true]), ([true,false,false],[true,false,true]), ([true,false,true],[true,true]), ([true,true,false],[false,false,true]), ([true,true,true],[true,true]), ([true,true],[false,false,true])] [((15,0),1)] (by decide +kernel)

lemma block1 : St 3 3 (single (15,1) 1) := by
  simpa only [toPop_cons,toPop_nil,add_zero] using
    block_ok [([false],[]), ([],[false,false]), ([true,false],[true,false,false]), ([false,false,false],[false,false]), ([false,false],[true,true]), ([false,true,false],[false,true]), ([false,true,true],[false,true]), ([false,true],[true]), ([true],[false,false,true]), ([false,false,true],[true,true]), ([true,false,false],[true,false,true]), ([true,false,true],[true,true]), ([true,true,false],[true,true]), ([true,true,true],[true,true])] [((15,1),1)] (by decide +kernel)

lemma block2 : St 3 3 (single (6,0) 1 + single (9,1) 1) := by
  simpa only [toPop_cons,toPop_nil,add_zero] using
    block_ok [([],[false]), ([false],[true]), ([true],[false,false]), ([false,true],[false,true,false]), ([true,false],[true,false,false]), ([false,false,false],[false,false]), ([false,false,true],[false,false]), ([false,true,false],[false,true,true]), ([false,true,true],[false,false]), ([true,false,false],[true,false,true]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,true],[true,false,true])] [((6,0),1),((9,1),1)] (by decide +kernel)

lemma block3 : St 3 3 (single (7,0) 1 + single (8,1) 1) := by
  simpa only [toPop_cons,toPop_nil,add_zero] using
    block_ok [([],[false]), ([false],[true]), ([true],[false,false]), ([false,true],[false,true,false]), ([true,false],[true,false,false]), ([false,false,false],[false,false]), ([false,true,false],[false,true,true]), ([false,true,true],[false,false]), ([true,false,false],[true,false,true]), ([true,false,true],[true,true]), ([true,true,false],[true,true]), ([true,true],[false,false,true]), ([false,false,true],[true,true,true])] [((7,0),1),((8,1),1)] (by decide +kernel)

def recv0 (a x y : ℕ) : Multiset ℕ := replicate a 15 + replicate x 6 + replicate y 7
def recv1 (b x y : ℕ) : Multiset ℕ := replicate b 15 + replicate x 9 + replicate y 8

theorem receivers (a b x y : ℕ) :
    Groups 3 (a+b+x+y) (loads 0 (recv0 a x y) + loads 1 (recv1 b x y)) := by
  have h := (((block0.groups a).add (block1.groups b)).add (block2.groups x)).add (block3.groups y)
  have e (n : ℕ) (k : ℕ × ℕ) : n • (single k 1 : Pop) = single k n := by
    ext; simp [single_apply]
  simp only [smul_add,e] at h
  simp only [recv0,recv1,loads_add,loads_rep]
  convert h using 1
  abel

lemma recv0_stats (a x y) :
    (recv0 a x y).card = a+x+y ∧ (recv0 a x y).sum = a*15+x*6+y*7 ∧
    ∀ u ∈ recv0 a x y, u ≤ 15 := by
  simp [recv0,Multiset.mem_replicate]
  intros; omega
lemma recv1_stats (b x y) :
    (recv1 b x y).card = b+x+y ∧ (recv1 b x y).sum = b*15+x*9+y*8 ∧
    ∀ u ∈ recv1 b x y, u ≤ 15 := by
  simp [recv1,Multiset.mem_replicate]
  intros; omega

end Cup
