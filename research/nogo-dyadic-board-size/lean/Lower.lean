import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/- The comparison rule for G - q, specialized to q = 0 and q = 2^(-e).
   Black (Left) is true. There is no assumption on values of options. -/
namespace NoGo

abbrev Point (s : ℕ) := Fin s × Fin s
abbrev Board (s : ℕ) := Point s → Option Bool
variable {s : ℕ}

def Adj (p q : Point s) : Prop :=
  (p.1.val - q.1.val) + (q.1.val - p.1.val) +
  (p.2.val - q.2.val) + (q.2.val - p.2.val) = 1

-- A nonempty monochrome set closed under adjacency in its color is a
-- nonempty union of groups. Testing all such sets tests each group.
def Legal (b : Board s) : Prop :=
  ∀ (c : Bool) (S : Set (Point s)), S.Nonempty →
    (∀ p ∈ S, b p = some c) →
    (∀ p ∈ S, ∀ q, Adj p q → b q = some c → q ∈ S) →
    ∃ p ∈ S, ∃ q, Adj p q ∧ b q = none

def Move (b : Board s) (c : Bool) (t : Board s) : Prop :=
  Legal t ∧ ∃ p, b p = none ∧ t p = some c ∧ ∀ q, q ≠ p → t q = b q

def holes (b : Board s) : Finset (Point s) :=
  Finset.univ.filter fun p => b p = none

@[simp] lemma hole (b : Board s) (p) : p ∈ holes b ↔ b p = none := by
  simp [holes]

lemma decreases {b t : Board s} {c} (h : Move b c t) : (holes t).card < (holes b).card := by
  obtain ⟨_, p, hp, hp', he⟩ := h
  apply Finset.card_lt_card
  constructor
  · intro q hq
    simp only [hole] at hq ⊢
    by_cases h : q = p
    · exact h.symm ▸ hp
    · exact (he q h).symm.trans hq
  · intro hs
    have := (hole t p).mp (hs ((hole b p).mpr hp))
    simp [hp'] at this

lemma has_liberty {b t : Board s} {c} (h : Move b c t) : 0 < (holes t).card := by
  obtain ⟨ht, p, _, hpt, _⟩ := h
  obtain ⟨_, _, q, _, hq⟩ :=
    ht c {a | t a = some c} ⟨p,hpt⟩ (fun _ h' => h') (fun _ _ _ _ h' => h')
  exact Finset.card_pos.mpr ⟨q,(hole t q).mpr hq⟩

inductive Target
  | zero
  | unit (e : ℕ)

def Target.rank : Target → ℕ
  | .zero => 0
  | .unit e => e+1

def Target.move : Target → Bool → Target → Prop
  | .zero, _, _ => False
  | .unit _, true, v => v = .zero
  | .unit 0, false, _ => False
  | .unit (e+1), false, v => v = .unit e

lemma target_lt {q v : Target} {c} (h : q.move c v) : v.rank < q.rank := by
  cases q with
  | zero => cases h
  | unit e =>
    cases c <;> cases e <;> simp [Target.move] at h <;> subst v <;> simp [Target.rank]

-- The player c to start loses in b - q. Moves in the number use !c.
def Loses (b : Board s) (q : Target) (c : Bool) : Prop :=
  (∀ t, Move b c t → ¬Loses t q (!c)) ∧
  (∀ v, q.move (!c) v → ¬Loses b v (!c))
termination_by (holes b).card + q.rank
decreasing_by
  · exact Nat.add_lt_add_right (decreases (by assumption)) _
  · exact Nat.add_lt_add_left (target_lt (by assumption)) _

abbrev LeU (b : Board s) (e : ℕ) := Loses b (.unit e) true
abbrev GeU (b : Board s) (e : ℕ) := Loses b (.unit e) false
abbrev LeZ (b : Board s) := Loses b .zero true
abbrev GeZ (b : Board s) := Loses b .zero false
def Exact (b : Board s) (e : ℕ) := LeU b e ∧ GeU b e

lemma le_next (b : Board s) (e : ℕ) :
    LeU b (e+1) ↔ (∀ t, Move b true t → ¬GeU t (e+1)) ∧ ¬GeU b e := by
  unfold LeU GeU
  rw [Loses]
  simp [Target.move]

lemma ge_unit (b : Board s) (e : ℕ) :
    GeU b e ↔ (∀ t, Move b false t → ¬LeU t e) ∧ ¬LeZ b := by
  unfold GeU LeU LeZ
  rw [Loses]
  simp [Target.move]

lemma zero_test (b : Board s) (c : Bool) :
    Loses b .zero c ↔ ∀ t, Move b c t → ¬Loses t .zero (!c) := by
  rw [Loses]
  simp [Target.move]

-- Use the two failed comparisons to descend until both bounds match.
theorem descend (b : Board s) (e : ℕ) (h : GeU b (e+1)) (k : ¬GeU b e) :
    ∃ t : Board s, (holes t).card < (holes b).card ∧ Exact t e := by
  have u := (ge_unit b _).mp h
  have fail : ¬∀ t, Move b false t → ¬LeU t e :=
    fun ok => k ((ge_unit _ _).mpr ⟨ok,u.2⟩)
  obtain ⟨t,ht,lt⟩ := by
    simpa only [not_forall, Classical.not_imp, not_not] using fail
  by_cases gt : GeU t e
  · exact ⟨t,decreases ht,lt,gt⟩
  have fail' : ¬∀ z, Move t true z → ¬GeU z (e+1) :=
    fun ok => u.1 t ht ((le_next _ _).mpr ⟨ok,gt⟩)
  obtain ⟨z,hz,gz⟩ := by
    simpa only [not_forall, Classical.not_imp, not_not] using fail'
  have kz : ¬GeU z e := by
    intro bad
    exact ((Loses.eq_1 ..).mp lt).1 z hz bad
  obtain ⟨w,hw,eq⟩ := descend z e gz kz
  exact ⟨w,lt_trans hw (lt_trans (decreases hz) (decreases ht)),eq⟩
termination_by (holes b).card
decreasing_by exact lt_trans (decreases hz) (decreases ht)

theorem vacancy_bound (b : Board s) (e : ℕ) (h : Exact b e) : e+2 ≤ (holes b).card := by
  induction e generalizing b with
  | zero =>
    have hz := ((ge_unit b _).mp h.2).2
    have fail := mt (zero_test b true).mpr hz
    obtain ⟨t, ht, _⟩ := by
      simpa only [not_forall, Classical.not_imp, not_not] using fail
    have := has_liberty ht
    have := decreases ht
    omega
  | succ e ih =>
    obtain ⟨t,ht,eq⟩ := descend b e h.2 ((le_next b e).mp h.1).2
    have := ih t eq
    omega


-- The empty board cannot have a positive value. Prove the needed
-- comparison to zero and the mirror principle directly.
lemma positive (b : Board s) (e : ℕ) :
    (LeZ b → LeU b e) ∧ (GeU b e → GeZ b) := by
  constructor
  · intro lb
    apply (Loses.eq_1 ..).mpr
    constructor
    · intro t ht g
      exact (zero_test b true).mp lb t ht ((positive t e).2 g)
    · cases e with
      | zero => intro v h; cases h
      | succ i =>
        intro v h
        have hv : v = .unit i := h
        subst v
        exact fun g => ((ge_unit b i).mp g).2 lb
  · intro gb
    apply (zero_test b false).mpr
    intro t ht l
    exact ((ge_unit b e).mp gb).1 t ht ((positive t e).1 l)
termination_by (holes b).card
decreasing_by all_goals exact decreases ht

def flip (b : Board s) : Board s := fun p => (b p).map Bool.not

lemma flip_twice (b : Board s) : flip (flip b) = b := by
  funext p
  simp only [flip]
  cases b p <;> simp

lemma flip_occupied (b : Board s) (p) (c : Bool) : flip b p = some c ↔ b p = some (!c) := by
  simp only [flip]
  cases b p <;> simp

lemma flip_empty (b : Board s) (p) : flip b p = none ↔ b p = none := by
  simp [flip]

lemma flip_legal {b : Board s} (h : Legal b) : Legal (flip b) := by
  intro c S ne mono closed
  obtain ⟨p,hp,q,adj,hq⟩ := h (!c) S ne (fun a ha => (flip_occupied ..).mp (mono a ha))
    (fun a ha v av hv => closed a ha v av ((flip_occupied ..).mpr hv))
  exact ⟨p,hp,q,adj,(flip_empty ..).mpr hq⟩

lemma flip_move {b t : Board s} {c} (h : Move b c t) : Move (flip b) (!c) (flip t) := by
  obtain ⟨leg,p,hb,ht,out⟩ := h
  exact ⟨flip_legal leg,p,(flip_empty ..).mpr hb, by simp [flip,ht],
    fun q neq => by simp only [flip,out q neq]⟩

lemma mirror (b : Board s) (c : Bool) : Loses b .zero c ↔ Loses (flip b) .zero (!c) := by
  rw [zero_test,zero_test]
  constructor
  · intro l t ht v
    have h := flip_move ht
    rw [flip_twice, Bool.not_not] at h
    apply l _ h
    apply (mirror (flip t) (!c)).mpr
    rwa [flip_twice]
  · intro l t ht v
    exact l _ (flip_move ht) ((mirror t (!c)).mp v)
termination_by (holes b).card
decreasing_by
  · have z := flip_move ht
    rw [flip_twice] at z
    exact decreases z
  · exact decreases ht

def stones (b : Board s) (c : Bool) := Finset.univ.filter fun p => b p = some c
def Balanced (b : Board s) : Prop := (stones b true).card = (stones b false).card

theorem area_bound (b : Board s) (e : ℕ) (h : Exact b e) (bal : Balanced b) : e+4 ≤ s*s := by
  have hn : ∃ p, b p ≠ none := by
    by_contra! hem
    have eq : flip b = b := by funext p; simp [flip,hem]
    have hz := (mirror b false).mp ((positive b e).2 h.2)
    rw [eq] at hz
    exact ((ge_unit b _).mp h.2).2 hz
  have hs : 0 < (stones b true).card ∧ 0 < (stones b false).card := by
    obtain ⟨p,hp⟩ := hn
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hp
    have hh : 0 < (stones b c).card :=
      Finset.card_pos.mpr ⟨p,by simp [stones,hc]⟩
    unfold Balanced at bal
    cases c <;> omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hs.1
  obtain ⟨o,ho⟩ := Finset.card_pos.mp hs.2
  simp [stones] at hx ho
  have hxo : x ≠ o := by rintro rfl; simp [hx] at ho
  have m := Finset.card_le_univ (insert x (insert o (holes b)))
  rw [Finset.card_insert_of_notMem (by simp [hxo,hx]),
      Finset.card_insert_of_notMem (by simp [ho])] at m
  simp only [Point,Fintype.card_prod,Fintype.card_fin] at m
  have := vacancy_bound b e h
  omega


-- Reachability from empty. Absence of a liberty would let a dead
-- monochrome set persist in the larger board.
def Subboard (a b : Board s) := ∀ p c, a p = some c → b p = some c

lemma Legal.sub {a b : Board s} (leg : Legal b) (sub : Subboard a b) : Legal a := by
  intro c S ne mono closed
  by_contra no
  have occupied : ∀ p ∈ S, ∀ q, Adj p q → ∃ d, a q = some d := by
    intro p hp q hq
    exact Option.ne_none_iff_exists'.mp (fun h => no ⟨p,hp,q,hq,h⟩)
  have cl : ∀ p ∈ S, ∀ q, Adj p q → b q = some c → q ∈ S := by
    intro p hp q hq bc
    obtain ⟨d,hd⟩ := occupied p hp q hq
    have dc := Option.some.inj ((sub q d hd).symm.trans bc)
    exact closed p hp q hq (dc ▸ hd)
  obtain ⟨p,hp,q,hq,blank⟩ := leg c S ne (fun p hp => sub p c (mono p hp)) cl
  obtain ⟨d,hd⟩ := occupied p hp q hq
  cases (blank.symm.trans (sub q d hd))

def erase (b : Board s) (p : Point s) : Board s := fun q => if q = p then none else b q

lemma erase_sub (b : Board s) (p : Point s) : Subboard (erase b p) b := by
  intro q c h
  by_cases he : q = p
  · simp [erase,he] at h
  · simpa [erase,he] using h

lemma restore {b : Board s} {p : Point s} {c : Bool} (leg : Legal b) (h : b p = some c) :
    Move (erase b p) c b :=
  ⟨leg,p,by simp [erase],h,fun q hn => by simp [erase,hn]⟩

lemma erase_count (b : Board s) (p : Point s) (c : Bool) :
    stones (erase b p) c = (stones b c).erase p := by
  ext q
  by_cases eq : q = p <;> simp [stones,erase,eq]

inductive Reached : Board s → Prop
  | start : Reached (fun _ => none)
  | pair {a t b : Board s} (h : Reached a) (x : Move a true t) (o : Move t false b) :
      Reached b

theorem reachable (b : Board s) (leg : Legal b) (bal : Balanced b) : Reached b := by
  unfold Balanced at bal
  by_cases h : (stones b true).card = 0
  · have zero : ∀ c, (stones b c).card = 0 := by intro c; cases c <;> omega
    have he : b = fun _ => none := by
      funext p
      cases hbp : b p with
      | none => rfl
      | some c =>
        have hp : 0 < (stones b c).card := Finset.card_pos.mpr ⟨p,by simp [stones,hbp]⟩
        exact False.elim ((Nat.ne_of_gt hp) (zero c))
    exact he.symm ▸ Reached.start
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (stones b true).card by omega)
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < (stones b false).card by omega)
  have bx : b x = some true := by simpa [stones] using hx
  have bo : b o = some false := by simpa [stones] using ho
  have neq : x ≠ o := by rintro rfl; simp [bx] at bo
  let t := erase b o
  let a := erase t x
  have tl : Legal t := leg.sub (erase_sub b o)
  have al : Legal a := tl.sub (erase_sub t x)
  have tx : t x = some true := by simp [t, erase, neq, bx]
  have black : (stones a true).card = (stones b true).card - 1 := by
    unfold a t
    rw [erase_count, erase_count, Finset.erase_eq_of_notMem (show o ∉ stones b true by simp [stones,bo]),
      Finset.card_erase_of_mem hx]
  have white : (stones a false).card = (stones b false).card - 1 := by
    unfold a
    rw [erase_count, Finset.erase_eq_of_notMem (by simp [stones, tx])]
    unfold t
    rw [erase_count, Finset.card_erase_of_mem ho]
  have ab : Balanced a := by unfold Balanced; omega
  exact .pair (reachable a al ab) (restore tl tx) (restore leg bo)
termination_by (stones b true).card
decreasing_by
  change (stones a true).card < (stones b true).card
  omega

end NoGo
#print axioms NoGo.vacancy_bound
#print axioms NoGo.area_bound
#print axioms NoGo.reachable
