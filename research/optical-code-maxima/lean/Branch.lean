import Model

namespace OOC
variable {k v : ℕ} {x : ℕ → ZMod v} {s t : State}

def Q.reindex (f : ℕ → ℕ) (q : Q) : Q := ⟨f q.a, f q.b, f q.c, f q.d⟩

def permCheck (k : ℕ) (f g : ℕ → ℕ) : Bool :=
  (List.range k).all fun i =>
    f i < k && g i < k && f (g i) == i && g (f i) == i &&
    decide (f i < 2) == decide (i < 2)

theorem reindexed {f g : ℕ → ℕ} (h : permCheck k f g) (G : Good k x) :
    Good k (x ∘ f) := by
  simp only [permCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true,
     decide_eq_true_eq,beq_iff_eq, and_assoc, decide_eq_decide] at h
  have fi : ∀ {i j}, i < k → j < k → f i = f j → i = j := by
    intro i j hi hj e
    rw [← (h i hi).2.2.2.1, ← (h j hj).2.2.2.1,e]
  have iff' : ∀ {q : Q}, q.a < k → q.b < k → q.c < k → q.d < k →
      (RealQ k (x ∘ f) q ↔ RealQ k x (q.reindex f)) := by
    intro q ha hb hc hd
    have ne : ∀ {i j}, i < k → j < k → (f i ≠ f j ↔ i ≠ j) :=
      fun hi hj => not_congr ⟨fi hi hj,congrArg f⟩
    simp only [RealQ,form_iff,Q.reindex,Function.comp_apply,ha,hb,hc,hd,
      (h _ ha).1,(h _ hb).1,(h _ hc).1,(h _ hd).1,ne ha hb,ne hc hd,
      ne ha hc,ne hb hd,ne ha hd,ne hb hc]
  have liftQ : ∀ {q}, RealQ k (x ∘ f) q → RealQ k x (q.reindex f) := by
    intro q hq
    obtain ⟨a,b,c,d,_⟩ := form_iff.mp hq.1
    exact (iff' a b c d).mp hq
  refine ⟨G.bound,fun i j hi hj e => fi hi hj (G.inj _ _ (h i hi).1 (h j hj).1 e),?_,?_,?_⟩
  · intro q r hq hr ea eb
    have e := G.unique (liftQ hq) (liftQ hr) (congrArg f ea) (congrArg f eb)
    obtain ⟨_,_,c,d,_⟩ := form_iff.mp hq.1
    obtain ⟨_,_,c',d',_⟩ := form_iff.mp hr.1
    have ec := fi c c' (congrArg Q.c e)
    have ed := fi d d' (congrArg Q.d e)
    cases q; cases r; simp_all only
  · intro a b ha hb hab
    have orig := G.rich (f a) (f b) (h a ha).1 (h b hb).1 (fun e => hab (fi ha hb e))
    unfold Exc at *
    rw [(h a ha).2.2.2.2,(h b hb).2.2.2.2] at orig
    rw [orig]
    constructor
    · rintro ⟨c,d,hr⟩
      obtain ⟨_,_,hc,hd,_⟩ := form_iff.mp hr.1
      refine ⟨g c,g d,(iff' ha hb (h c hc).2.1 (h d hd).2.1).mpr ?_⟩
      simp only [Q.reindex,(h c hc).2.2.1,(h d hd).2.2.1]
      exact hr
    · rintro ⟨c,d,hr⟩
      exact ⟨_,_,liftQ hr⟩
  · intro d hd hz
    apply G.spread d hd
    intro i hi
    have h0 : 0 < k := by have := G.bound; omega
    have e := hz (g i) (h i hi).2.1
    have e' := hz (g 0) (h 0 h0).2.1
    simp only [Function.comp_apply,(h i hi).2.2.1,(h 0 h0).2.2.1] at e e'
    linear_combination e - e'

/-- An unordered pair of sorted pairs of indices, for sum equalities. -/
def sort2 {α : Type} [LinearOrder α] (a b : α) := (min a b,max a b)
def Q.key (q : Q) :=
  let u := sort2 q.a q.d
  let w := sort2 q.b q.c
  if u.1 ≤ w.1 then (u,w) else (w,u)

theorem key_real {q r : Q} (h : q.key = r.key) (hr : RealQ k x r) (hf : q.form k) :
    RealQ k x q := by
  let sum := fun p : ℕ × ℕ => x p.1 + x p.2
  have so (i j : ℕ) : sum (sort2 i j) = x i + x j := by
    rcases le_total i j with e|e
    · simp [sum,sort2,min_eq_left e,max_eq_right e]
    · simp [sum,sort2,min_eq_right e,max_eq_left e,add_comm]
  have test (t : Q) : x t.a - x t.b = x t.c - x t.d ↔
      sum t.key.1 = sum t.key.2 := by
    unfold Q.key
    dsimp only
    split <;> rw [so,so] <;> constructor <;> intro e <;> first
      | linear_combination e
      | linear_combination -e
  exact ⟨hf,(test q).mpr (by rw [h]; exact (test r).mp hr.2)⟩

def allQ (k a b : ℕ) : List Q :=
  (List.range k).flatMap fun c => (List.range k).map fun d => ⟨a,b,c,d⟩

def options (k a b : ℕ) (s : State) :=
  let u := used s
  (allQ k a b).filter fun q => q.form k && (q.mask &&& u == 0)

def legal (k a b : ℕ) (s : State) : Bool :=
  a < b && b < k && 1 < b && !(used s).testBit (num a b)

theorem options_ex {a b} (G : Good k x) (S : Holds k x s) (h : legal k a b s) :
    ∃ q ∈ options k a b s, RealQ k x q := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hab,hb⟩,hb'⟩,free⟩ := h
  obtain ⟨c,d,hr⟩ := (G.rich a b (by omega) hb (by omega)).mp (by unfold Exc; omega)
  obtain ⟨_,_,hc,hd,_⟩ := form_iff.mp hr.1
  refine ⟨_,List.mem_filter.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨hr.1,
    beq_iff_eq.mpr (new_mask G S hr free)⟩⟩,hr⟩
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
    List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩⟩

def Bad (k : ℕ) (vs : List ℕ) (s : State) :=
  ∀ v ∈ vs, ∀ x : ℕ → ZMod v, Good k x → Holds k x s → False

structure Ref (k : ℕ) (vs : List ℕ) where
  st : State
  valid : Bad k vs st

variable {vs : List ℕ}
abbrev Link (k : ℕ) (vs : List ℕ) := Ref k vs × List ℕ × List ℕ
def atL (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0

def linkOK (s : State) (l : Link k vs) : Bool :=
  let f := atL l.2.1
  let g := atL l.2.2
  let table := s.map Q.key
  permCheck k f g && l.1.st.all fun q => q.form k && table.contains (q.reindex f).key

theorem link_sound (l : Link k vs) (h : linkOK s l) : Bad k vs s := by
  simp only [linkOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,List.mem_map] at h
  intro v hv x G S
  apply l.1.valid v hv _ (reindexed h.1 G)
  intro q hq
  obtain ⟨hf,r,hr,he⟩ := h.2 q hq
  have hh := h.1
  simp only [permCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,and_assoc] at hh
  obtain ⟨ha,hb,hc,hd,hab,hcd,hac,hbd,he'⟩ := form_iff.mp hf
  have ne : ∀ {i j}, i < k → j < k → i ≠ j → atL l.2.1 i ≠ atL l.2.1 j := by
    intro i j hi hj hn e
    apply hn
    rw [← (hh i hi).2.2.2.1, ← (hh j hj).2.2.2.1, e]
  exact ⟨hf,(key_real he.symm (S r hr) (form_iff.mpr
    ⟨(hh _ ha).1,(hh _ hb).1,(hh _ hc).1,(hh _ hd).1,ne ha hb hab,
      ne hc hd hcd,ne ha hc hac,ne hb hd hbd,he'.imp (ne ha hd) (ne hb hc)⟩)).2⟩

def linksOK (s : State) : List Q → List (Link k vs) → Bool
  | [], [] => true
  | q::qs,l::ls => linkOK (q::s) l && linksOK s qs ls
  | _,_ => false

theorem links_sound {ls : List (Link k vs)} {qs : List Q} (h : linksOK s qs ls) :
    ∀ q ∈ qs, Bad k vs (q::s) := by
  induction qs generalizing ls with
  | nil => simp
  | cons r qs ih =>
    cases ls with
    | nil => simp [linksOK] at h
    | cons l ls =>
      simp only [linksOK,Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with e|e
      · subst q; exact link_sound l h.1
      · exact ih h.2 q e

def branch (s : State) (a b : ℕ) (ls : List (Link k vs))
    (h : (legal k a b s && linksOK s (options k a b s) ls) = true) : Ref k vs :=
  ⟨s,by
    intro v hv x G S
    obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨q,hq,hq'⟩ := options_ex G S hl
    apply links_sound ho q hq v hv x G
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · subst r; exact hq'
    · exact S r e⟩

end OOC
