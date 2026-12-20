import Model
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/- Link the recursive optimization problem to ordinary graph definitions.
   A drawing gives vertex labels to the cells. It lists cycle edges, and
   emits a closed neighborhood when its last neighbor becomes available. -/
namespace HexTree
namespace Drawing
variable {V : Type}

structure Four (V : Type) where
  a : V
  b : V
  c : V
  d : V

-- Frame entries are x,y and their previous neighbors (themselves at root).
def port (h : Four V) (f : V → Bool) := tag (f h.a) (f h.b) (f h.c) (f h.d)

def selection (v : Four V) (f : V → Bool) : Bits :=
  ⟨f v.a,f v.b,f v.c,f v.d⟩

def left (k : Kind) (h v : Four V) : Four V :=
  match k with
  | .tip => h
  | .one z =>
    if z.val == 0 then ⟨v.a,v.b,h.a,v.c⟩
    else if z.val == 1 then ⟨v.b,v.c,v.a,v.d⟩
    else ⟨v.c,v.d,v.b,h.b⟩
  | .fork => ⟨v.a,v.b,h.a,v.c⟩

def right (k : Kind) (h v : Four V) : Four V :=
  match k with
  | .fork => ⟨v.c,v.d,v.b,h.b⟩
  | _ => h

structure Track (V : Type) where
  fresh : List V
  edges : List (V × V)
  balls : List (List V)

def blank : Track V := ⟨[],[],[]⟩

def face (k : Kind) (h v : Four V) : Track V :=
  let x := h.a
  let y := h.b
  let a := v.a
  let b := v.b
  let c := v.c
  let d := v.d
  ⟨[a,b,c,d], [(x,a),(a,b),(b,c),(c,d),(d,y),(y,x)],
    [x,y,a,h.c] :: [y,x,d,h.d] ::
    match k with
    | .tip => [[a,x,b],[b,a,c],[c,b,d],[d,c,y]]
    | .one z =>
      if z.val == 0 then [[c,b,d],[d,c,y]]
      else if z.val == 1 then [[a,x,b],[d,c,y]]
      else [[a,x,b],[b,a,c]]
    | .fork => []⟩

def collect (k : Kind) (h v : Four V) (P Q : Track V) : Track V :=
  let C := face k h v
  ⟨C.fresh ++ (P.fresh ++ Q.fresh), C.edges ++ P.edges ++ Q.edges,
    C.balls ++ P.balls ++ Q.balls⟩

inductive Draw : Tree → Four V → Track V → Prop where
  | tip (h v : Four V) : Draw .tip h (collect .tip h v blank blank)
  | one {t z h v P} : Draw t (left (.one z) h v) P →
      Draw (.one z t) h (collect (.one z) h v P blank)
  | fork {l r h v P Q} :
      Draw l (left .fork h v) P → Draw r (right .fork h v) Q →
      Draw (.fork l r) h (collect .fork h v P Q)

def tests (T : Track V) (i : Bool) (f : V → Bool) : Bool :=
  T.edges.all (fun e => !(i && f e.1 && f e.2)) &&
  T.balls.all (fun C => C.any f)

theorem ports (k : Kind) (h v : Four V) (f : V → Bool) :
    fstPort k (port h f) (selection v f) = port (left k h v) f ∧
    sndPort k (port h f) (selection v f) = port (right k h v) f := by
  have hx : ∀ a b p q, x (tag a b p q) = a := by decide
  have hy : ∀ a b p q, y (tag a b p q) = b := by decide
  cases k with
  | one z =>
    simp only [fstPort,sndPort,port,selection,left,right,hx,hy]
    split <;> first | exact ⟨rfl,trivial⟩ | split <;> exact ⟨rfl,trivial⟩
  | _ => simp [fstPort,sndPort,port,selection,left,right,hx,hy]

theorem faceTest (k : Kind) (h v : Four V) (i : Bool) (f : V → Bool) :
    here k i (port h f) (selection v f) = tests (face k h v) i f := by
  rcases k with _|z|_
  all_goals try (obtain rfl|rfl|rfl := (show z = 0 ∨ z = 1 ∨ z = 2 by revert z; decide))
  all_goals
    simp only [tests,port,selection,face,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
      show (0 : Turn).val = 0 from rfl, show (1 : Turn).val = 1 from rfl,
      show (2 : Turn).val = 2 from rfl,reduceCtorEq,↓reduceIte, Nat.reduceBEq]
    generalize f h.a = x' ; generalize f h.b = y'
    generalize f h.c = u ; generalize f h.d = w
    generalize f v.a = a ; generalize f v.b = b
    generalize f v.c = c ; generalize f v.d = d
    revert i x' y' u w a b c d
    decide +kernel

def weight (L : List V) (f : V → Bool) := (L.map fun a => (f a).toNat).sum

def Paired (P : Piece) (h : Four V) (T : Track V) (q : P.Choice) (f : V → Bool) :=
  P.weight q = weight T.fresh f ∧
  ∀ i, P.valid i (port h f) q ↔ tests T i f = true

def Corresponds (P : Piece) (h : Four V) (T : Track V) :=
  (∀ f, ∃ q, Paired P h T q f) ∧
  (∀ q, ∃ bs : List Bool, bs.length = T.fresh.length ∧
    ∀ f : V → Bool, T.fresh.map f = bs → Paired P h T q f)

theorem pairStep {P Q : Piece} {h v : Four V} {T U : Track V} {k : Kind}
    {p : P.Choice} {q : Q.Choice} {f : V → Bool}
    (hl : Paired P (left k h v) T p f) (hr : Paired Q (right k h v) U q f) :
    Paired (addCell k P Q) h (collect k h v T U) (selection v f,p,q) f := by
  constructor
  · change (selection v f).weight + P.weight p + Q.weight q = _
    rw [hl.1,hr.1]
    simp [weight,collect,face,Bits.weight,selection,Nat.add_assoc]
  · intro i
    change here k i (port h f) (selection v f) = true ∧
      P.valid i (fstPort k (port h f) (selection v f)) p ∧
      Q.valid i (sndPort k (port h f) (selection v f)) q ↔ _
    rw [faceTest,(ports k h v f).1,(ports k h v f).2,hl.2,hr.2]
    simp only [tests,collect,List.all_append,Bool.and_eq_true]
    grind

theorem noCells (h : Four V) : Corresponds dummy h blank :=
  ⟨fun _ => ⟨(),rfl,by simp [dummy,tests,blank]⟩,
   fun _ => ⟨[],rfl,fun _ _ => ⟨rfl,by simp [dummy,tests,blank]⟩⟩⟩

theorem correspondenceStep {P Q : Piece} {h v : Four V} {T U : Track V} {k : Kind}
    (hl : Corresponds P (left k h v) T) (hr : Corresponds Q (right k h v) U) :
    Corresponds (addCell k P Q) h (collect k h v T U) := by
  constructor
  · intro f
    obtain ⟨p,hp⟩ := hl.1 f
    obtain ⟨q,hq⟩ := hr.1 f
    exact ⟨_,pairStep hp hq⟩
  · rintro ⟨⟨a,b,c,d⟩,p,q⟩
    obtain ⟨xs,hx,hp⟩ := hl.2 p
    obtain ⟨ys,hy,hq⟩ := hr.2 q
    refine ⟨a::b::c::d::(xs++ys),?_,?_⟩
    · simp [collect,face,hx,hy]
    intro f he
    simp only [collect,face,List.cons_append,List.nil_append,List.map_cons,
      List.map_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,he⟩ := he
    have hu := List.append_inj he ((List.length_map f).trans hx.symm)
    exact pairStep (hp _ hu.1) (hq _ hu.2)

theorem correspondence {t : Tree} {h : Four V} {T} (D : Draw t h T) :
    Corresponds t.piece h T := by
  induction D with
  | tip => exact correspondenceStep (noCells _) (noCells _)
  | one _ ih => exact correspondenceStep ih (noCells _)
  | fork _ _ ih il => exact correspondenceStep ih il

-- A graph and a drawing agree if the six-cycles give exactly the edges,
-- and the emitted neighborhoods are exactly the closed neighborhoods.
def Closed (A : V → V → Prop) (u : V) (B : List V) :=
  ∀ w, w ∈ B ↔ u = w ∨ A u w

structure Represents (T : Track V) (A : V → V → Prop) : Prop where
  edges : ∀ u w, A u w ↔ (u,w) ∈ T.edges ∨ (w,u) ∈ T.edges
  allBalls : ∀ u, ∃ B ∈ T.balls, Closed A u B
  onlyBalls : ∀ B ∈ T.balls, ∃ u, Closed A u B

def Realizes (t : Tree) (A : V → V → Prop) :=
  ∃ x y T, Draw t ⟨x,y,x,y⟩ T ∧ Represents T A ∧
    (x::y::T.fresh).Nodup ∧ ∀ v : V, v ∈ (x::y::T.fresh)

def Dominates (A : V → V → Prop) (i : Bool) (f : V → Bool) : Prop :=
  (∀ u, f u = true ∨ ∃ w, A u w ∧ f w = true) ∧
  (i = true → ∀ u w, A u w → f u = true → f w = false)

theorem testIff {T : Track V} {A} (H : Represents T A) (f : V → Bool) (i : Bool) :
    tests T i f = true ↔ Dominates A i f := by
  simp only [tests,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨he,hb⟩
    constructor
    · intro u
      obtain ⟨B,hB,hc⟩ := H.allBalls u
      obtain ⟨w,hw,hf⟩ := hb _ hB
      rcases (hc w).1 hw with rfl|ha
      · exact Or.inl hf
      · exact Or.inr ⟨w,ha,hf⟩
    · rintro rfl u w ha hu
      rcases (H.edges u w).1 ha with h|h <;> simpa [hu] using he _ h
  · rintro ⟨hd,hi⟩
    constructor
    · rintro ⟨u,w⟩ h
      have ha := (H.edges u w).2 (Or.inl h)
      cases i
      · rfl
      cases hu : f u
      · rfl
      · exact hi rfl u w ha hu
    · intro B h
      obtain ⟨u,hc⟩ := H.onlyBalls _ h
      rcases hd u with hu|⟨w,ha,hw⟩
      · exact ⟨u,(hc u).2 (Or.inl rfl),hu⟩
      · exact ⟨w,(hc w).2 (Or.inr ha),hw⟩

theorem assign {L : List V} (h : L.Nodup) (bs : List Bool)
    (hl : bs.length = L.length) : ∃ f : V → Bool, L.map f = bs := by
  classical
  induction L generalizing bs with
  | nil => exact ⟨fun _ => false, by simp_all⟩
  | cons a L ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨ha,hn⟩ := List.nodup_cons.mp h
      obtain ⟨f,hf⟩ := ih hn bs (by simpa using hl)
      refine ⟨fun v => if v=a then b else f v,?_⟩
      rw [List.map_cons, if_pos rfl, ← hf]
      congr 1
      apply List.map_congr_left
      intro x hx
      exact if_neg (fun (e : x = a) => ha (e ▸ hx))

open Finset
variable [Fintype V]

def size (f : V → Bool) := (univ.filter (fun x => f x = true)).card

theorem cardEq {L : List V} (h : L.Nodup) (full : ∀ a, a ∈ L) (f : V → Bool) :
    size f = weight L f := by
  classical
  have e : (L.filter f).toFinset = univ.filter (fun x => f x = true) := by
    ext x
    simp [full]
  unfold size
  rw [← e, List.toFinset_card_of_nodup (h.filter f)]
  clear e h full
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold weight at *
    cases ha : f a <;> simp [ha,ih,Nat.add_comm]

def GraphNumber (A : V → V → Prop) (i : Bool) (n : Nat) : Prop :=
  Minimum (Dominates A i) size n

theorem origin (x y : Bool) : tag x y x y = tag x y false false := by
  cases x <;> cases y <;> rfl

theorem graphExact {t : Tree} {A : V → V → Prop} {i n}
    (R : Realizes t A) (H : Exact t i n) : GraphNumber A i n := by
  obtain ⟨x,y,T,d,reps,hn,full⟩ := R
  have cor := correspondence d
  constructor
  · obtain ⟨⟨a,b,q⟩,hv,hw⟩ := H.1
    obtain ⟨bs,hl,hp⟩ := cor.2 q
    obtain ⟨f,hf⟩ := assign hn (a::b::bs) (by simp [hl])
    simp only [List.map_cons,List.cons.injEq] at hf
    obtain ⟨rfl,rfl,hf⟩ := hf
    have pair := hp f hf
    refine ⟨f,(testIff reps f i).mp ?_,?_⟩
    · apply (pair.2 i).mp
      simp only [port,origin]
      exact hv
    · change (f x).toNat + (f y).toNat + t.piece.weight q = n at hw
      rw [cardEq hn full,← hw,pair.1]
      simp [weight,Nat.add_assoc]
  · intro f hv
    obtain ⟨q,pair⟩ := cor.1 f
    have v := (pair.2 i).mpr ((testIff reps f i).mpr hv)
    simp only [port,origin] at v
    have l := H.2 (f x,f y,q) v
    change n ≤ (f x).toNat + (f y).toNat + t.piece.weight q at l
    rw [cardEq hn full]
    rw [pair.1] at l
    simpa [weight,Nat.add_assoc] using l

end Drawing
end HexTree
