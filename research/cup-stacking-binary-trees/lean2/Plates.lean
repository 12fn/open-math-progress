import Seven

/-! Small weights need a wider choice of receiver loads. The plays here
use the bottom four levels of height-seven trees. -/
namespace Cup.Rows
open Large Fast Multiset Finsupp

def values (j : ℕ) (l : List ℕ) : AL := l.map fun x => ((x,j),1)
def labels (l : List ℕ) := l.foldr (fun x a => plus (tag 1 x) a) nil

lemma values_ok (j l) : toPop (values j l) = loads j l := by
  induction l with
  | nil => simp [values,toPop]
  | cons x l ih =>
    change toPop (((x,j),1) :: values j l) = loads j (x ::ₘ (l : Multiset ℕ))
    rw [toPop_cons,loads_cons,ih]

lemma labels_ok (l) : labels l = vec l := by
  induction l with
  | nil => simp [labels]
  | cons x l ih =>
    change plus (tag 1 x) (labels l) = vec (x ::ₘ (l : Multiset ℕ))
    rw [ih,← singleton_add,vec_add]
    congr 1
    simpa using (vec_rep 1 x).symm

def marked (n : ℕ) (K : ℕ) : ℕ → ℕ → AL
  | 0,i => if digit n i = 0 then [] else [((digit n i,0),1)]
  | m+1,i =>
    (if m+1 ≤ K then (if digit n i = 0 then [] else [((digit n i,m+1),1)]) else []) ++
      (marked n K m (2*i) ++ marked n K m (2*i+1))

lemma marked_ok (n K m i : ℕ) (a : Config)
    (f : ∀ p : V, p.length ≤ m →
      a p = digit n (p.foldl (fun j b => 2*j + b.toNat) i)) :
    toPop (marked n K m i) = pop K m a := by
  induction m generalizing i a with
  | zero =>
    have e := f [] le_rfl
    rw [marked,toPop_objL,pop,e]
    rfl
  | succ m ih =>
    have e := f [] (by simp)
    simp only [List.foldl_nil] at e
    have b (d : Bool) : toPop (marked n K m (2*i+d.toNat)) = pop K m (fun p => a (d::p)) :=
      ih _ _ (fun p hp => f (d::p) (by simpa using hp))
    rw [marked,toPop_append,toPop_append,pop,e]
    have b0 := b false
    have b1 := b true
    simp only [Bool.toNat_false,Bool.toNat_true,add_zero] at b0 b1
    rw [b0,b1]
    by_cases h : m+1 ≤ K
    · rw [if_pos h,if_pos h,toPop_objL];abel
    · rw [if_neg h,if_neg h,toPop_nil];abel

def Plate (v w : Vec) := ∃ x y, vec x = v ∧ vec y = w ∧ St 3 7 (loads 0 x + loads 1 y)
def Tiles (g : ℕ) (v w : Vec) :=
  ∃ x y, vec x = v ∧ vec y = w ∧ Groups 7 g (loads 0 x + loads 1 y)

def inspect (src dst : ℕ) (ms : List ℕ) (x y : List ℕ) :=
  verify 7 (CT.full 7) (fun d n => decide (4 ≤ d) || n == 1) src dst ms &&
  eqPop (marked dst 3 7 1) (values 0 x ++ values 1 y)

theorem plate (src dst : ℕ) (ms : List ℕ) (x y : List ℕ)
    (h : inspect src dst ms x y = true) : Plate (labels x) (labels y) := by
  simp only [inspect,verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨hd,he⟩,hs⟩,eq⟩ := h
  have hh (p : V) (hp : p.length ≤ 7) := scan_ok hs p [] rfl rfl hp
  simp only [List.nil_append,Bool.and_eq_true,beq_iff_eq,CT.full_get,
    Bool.or_eq_true,decide_eq_true_eq] at hh
  obtain ⟨a,ra,fa⟩ := via_ok (c := init 7) (n := src) (H := 7) (l := ms)
    (fun p hp => (hh p hp).1.symm) (by rwa [he])
  rw [he] at fa
  refine ⟨x,y,(labels_ok x).symm,(labels_ok y).symm,a,ra,?_,?_⟩
  · intro p hp
    rw [fa p (by omega)]
    exact (hh p (by omega)).2.resolve_left (by omega)
  · have g := eqPop_sound eq
    rwa [marked_ok dst 3 7 1 a fa,toPop_append,values_ok,values_ok] at g

lemma loads_mul (j n : ℕ) (p : Multiset ℕ) : loads j (n • p) = n • loads j p := by
  induction n <;> simp [succ_nsmul, *]

theorem copies {v w} (p : Plate v w) (n : ℕ) : Tiles n (mul n v) (mul n w) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := p
  refine ⟨n • x,n • y,vec_mul _ _,vec_mul _ _,?_⟩
  rw [loads_mul,loads_mul,← smul_add]
  exact h.groups n

theorem stack {v w u t i j} (a : Tiles i v w) (b : Tiles j u t) :
    Tiles (i+j) (plus v u) (plus w t) := by
  obtain ⟨x,y,rfl,rfl,g⟩ := a
  obtain ⟨z,r,rfl,rfl,f⟩ := b
  refine ⟨x+z,y+r,vec_add _ _,vec_add _ _,?_⟩
  rw [loads_add,loads_add,add_add_add_comm]
  exact g.add f

lemma groupTiles {s n X} (hs : 7 ≤ s) (g : Groups 7 (n * 2^(s-7)) X) :
    Groups s n X := by
  induction n generalizing X with
  | zero =>
    obtain ⟨ws,_,he,rfl⟩ := g
    rw [wsum_eq_zero ws (by simpa using he)]
    exact .nil _
  | succ n ih =>
    obtain ⟨ws,h,he,rfl⟩ := g
    rw [Nat.succ_mul] at he
    obtain ⟨p,q,hp,hq,e,sp,sq⟩ := wsum_split (St 3 7) ws _ _ he h
    have a := ih ⟨p,sp,hp,rfl⟩
    have b : St 3 s (wsum q) := Groups.real hs (by decide) ⟨q,sq,hq,rfl⟩
    rw [e]
    exact a.add (by simpa using b.groups 1)

end Cup.Rows
