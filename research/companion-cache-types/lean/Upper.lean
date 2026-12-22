import Model
namespace Companion
open Classical Function Finset
noncomputable section
variable {n : ℕ} {B : Type}
abbrev Marks (n : ℕ) := Finset (Slot n)
def ready (m : Marks n) (p : Page n B) (s : Slot n) : Prop :=
  fits s p ∧ s ∉ m ∧ (s = .inl p.1 ∨ Sum.inl p.1 ∈ m)
def main (p : Page n B) : {s // fits s p} :=
  ⟨.inl p.1, by simp [fits]⟩

def marking (n : ℕ) (B : Type) : Policy n B (Marks n) where
  init := ∅
  hit m _ _ := m
  load m _ p :=
    if h : ∃ s, ready m p s then
      (⟨h.choose, h.choose_spec.1⟩, insert h.choose m)
    else (main p, {Sum.inl p.1})

structure Good (c : Cache n B) (m : Marks n) : Prop where
  uniq : unique c
  typed : legal c
  closed : ∀ s ∈ m, ∃ p, c s = some p ∧ Sum.inl p.1 ∈ m
def covers (c : Cache n B) (m : Marks n) (o : Cache n B) : Prop :=
  ∀ s ∈ m, ∃ t, o t = c s

variable {c o : Cache n B} {m : Marks n} {p : Page n B} {s : Slot n}

theorem Good.insert' (g : Good c m) (a : ¬has c p) (r : ready m p s) :
    Good (put c s p) (insert s m) := by
  refine ⟨g.uniq.put' a, g.typed.put' r.1, ?_⟩
  intro t ht
  rcases mem_insert.mp ht with h | h
  · subst t; refine ⟨p, here .., mem_insert.mpr ?_⟩
    exact r.2.2.imp_left Eq.symm
  · obtain ⟨q,u,v⟩ := g.closed t h
    have ne : t ≠ s := by rintro rfl; exact r.2.1 h
    exact ⟨q,(away c p ne).trans u, mem_insert_of_mem v⟩

theorem blockage (g : Good c m) (a : ¬has c p) (b : ¬∃ s, ready m p s)
    (l : legal o) (hp : has o p) : ¬covers c m o := by
  have hm : Sum.inl p.1 ∈ m := by
    by_contra h
    exact b ⟨_, (main p).property, h, Or.inl rfl⟩
  have allS (j : Fin n) : Sum.inr j ∈ m := by
    by_contra h
    exact b ⟨.inr j, by simp [fits], h, Or.inr hm⟩
  have loc (t : Slot n) (q : Page n B) (u : o t = some q)
      (v : Sum.inl q.1 ∈ m) : t ∈ m := by
    cases t with
    | inl i => rw [l _ _ u i rfl] at v; exact v
    | inr j => exact allS j
  intro cv
  have lift (i : ↥m) : ∃ j : ↥m, o j.val = c i.val := by
    obtain ⟨q,u,v⟩ := g.closed i i.property
    obtain ⟨t,w⟩ := cv i i.property
    exact ⟨⟨t,loc t q (w.trans u) v⟩,w⟩
  choose f hf using lift
  have inj : Injective f := by
    intro i j e
    obtain ⟨q,u,_⟩ := g.closed i i.property
    apply Subtype.ext
    apply g.uniq _ _ q u
    rw [← hf j, ← e, hf i, u]
  obtain ⟨t,ht⟩ := hp
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨t,loc t p ht hm⟩
  exact a ⟨i.val,(hf i).symm.trans (by rw [hi]; exact ht)⟩

-- When a marked page is absent offline, reserve one offline fault.
def Bound (x : State n B (Marks n)) (o : Cache n B) (d : ℕ) : Prop :=
  Good x.c x.mem ∧
  x.cost ≤ (2*n+1)*d + x.mem.card ∧
  (¬covers x.c x.mem o → x.cost + (2*n+1) ≤ (2*n+1)*d + x.mem.card)

theorem advance {x : State n B (Marks n)} {d : ℕ} (a : Bound x o d)
    {o' : Cache n B} {d' : ℕ} (l : legal o') (h : has o' p)
    (step : (o' = o ∧ d' = d) ∨ d' = d+1) :
    Bound (if has x.c p then x else
      let y := (marking n B).load x.mem x.c p
      ⟨put x.c y.1.val p, y.2, x.cost + 1⟩) o' d' := by
  obtain ⟨g,u,v⟩ := a
  have u' : x.cost ≤ (2*n+1)*d' + x.mem.card := by
    rcases step with ⟨_,rfl⟩ | rfl
    · exact u
    · rw [Nat.mul_succ]; omega
  have v' : ¬covers x.c x.mem o' →
      x.cost + (2*n+1) ≤ (2*n+1)*d' + x.mem.card := by
    rcases step with ⟨rfl,rfl⟩ | rfl
    · exact v
    · rw [Nat.mul_succ]; omega
  split
  · exact ⟨g,u',v'⟩
  next miss =>
    simp only [marking]
    split
    next ex =>
      have r := ex.choose_spec
      refine ⟨g.insert' miss r, ?_, ?_⟩
      · simp only [card_insert_of_notMem r.2.1]; omega
      · intro bad
        have vc := v' (by
          intro yes; apply bad
          dsimp only
          intro t ht
          rcases mem_insert.mp ht with eq | ht
          · subst t; rw [here]; exact h
          · rw [away _ _ (show t ≠ ex.choose from by rintro rfl; exact r.2.1 ht)]
            exact yes t ht)
        simp only [card_insert_of_notMem r.2.1]; omega
    next no =>
      have vc := v' (blockage g miss no l h)
      have sz := card_le_univ x.mem
      rw [slots] at sz
      refine ⟨⟨g.uniq.put' miss,g.typed.put' (main p).property,?_⟩,?_,?_⟩
      · simp [main]; exact ⟨p.2,rfl⟩
      · simp only [card_singleton]; omega
      · intro bad; apply False.elim; apply bad
        intro t ht
        rw [mem_singleton.mp ht]; simp only [main, here]; exact h

theorem bound_run {xs : List (Page n B)} {d : ℕ} (r : Run xs o d) :
    Bound (play (marking n B) xs) o d := by
  induction r with
  | start =>
    simp [Bound,play,marking,covers]
    exact ⟨by simp [unique,empty],by simp [legal,empty],by simp⟩
  | hit r h ih =>
    rw [play]
    exact advance ih r.legal' h (.inl ⟨rfl,rfl⟩)
  | miss r a f ih =>
    rw [play]
    exact advance ih (r.legal'.put' f) ⟨_,here ..⟩ (.inr rfl)

theorem upper {xs : List (Page n B)} {d : ℕ} (r : Run xs o d) :
    (play (marking n B) xs).cost ≤ (2*n+1)*d + (2*n+1) := by
  apply le_trans (bound_run r).2.1
  exact Nat.add_le_add_left (by rw [← slots]; exact card_le_univ _) _
#print axioms upper
end
end Companion
