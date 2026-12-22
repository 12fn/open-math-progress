import Lower

abbrev Small := Fin 5
abbrev Table := List (List Pot)
def label {α : Type} [DecidableEq α] (p : Cache α) (x : α) : ℕ :=
  if x = p.1 then 0 else if x = p.2 then 1 else 2
def value {α : Type} [DecidableEq α] (u : Table) (i : ℕ) (p q : Cache α) : Pot :=
  (u.getD i []).getD (3 * label p q.1 + label p q.2) (0,0)
def advance {α : Type} [DecidableEq α] (m i : ℕ) (p : Cache α) (x : α) :=
  if miss p x then (i+1)%m else i

def validStep {α : Type} [DecidableEq α] (u : Table) (t : Test) (m i : ℕ)
    (p q : Cache α) (x : α) (a b : Bool) : Bool :=
  bounds false t (bill p x a) (bill q x b)
    (value u (advance m i p x) (act p x a) (act q x b)) (value u i p q)

def names : List Small := [0,1,2,3,4]
def checkU (u : Table) (t : Test) (m : ℕ) (word : ℕ → Bool) : Bool :=
  (List.range m).all fun i => names.all fun c => names.all fun e =>
    c == e || names.all fun x => [false,true].all fun b =>
      validStep u t m i (0,1) (c,e) x (word i) b

def code (p q : Cache ℕ) (_x z : ℕ) : Small :=
  if z=p.1 then 0 else if z=p.2 then 1 else if z=q.1 then 2 else if z=q.2 then 3 else 4
def decode (p q : Cache ℕ) (x : ℕ) (i : Small) : ℕ :=
  if i=0 then p.1 else if i=1 then p.2 else if i=2 then q.1 else if i=3 then q.2 else x

section
variable {f : ℕ → Small} {d : Small → ℕ} {p q : Cache ℕ} {x : ℕ}

def Good (f : ℕ → Small) (d : Small → ℕ) (p : Cache ℕ) :=
  d (f p.1) = p.1 ∧ d (f p.2) = p.2
theorem reflect_eq {x y : ℕ} (hx : d (f x) = x) (hy : d (f y) = y) :
    f x = f y ↔ x = y :=
  ⟨fun h => hx.symm.trans ((congrArg d h).trans hy),congrArg f⟩

theorem refl_miss (hp : Good f d p) (hx : d (f x) = x) :
    miss (pairMap f p) (f x) = miss p x := by
  simp [miss,pairMap,Ne,reflect_eq hx hp.1,reflect_eq hx hp.2]
theorem refl_label (hp : Good f d p) (hx : d (f x) = x) :
    label (pairMap f p) (f x) = label p x := by
  simp [label,pairMap,reflect_eq hx hp.1,reflect_eq hx hp.2]
theorem refl_val (hp : Good f d p) (hq : Good f d q) (u : Table) (i : ℕ) :
    value u i (pairMap f p) (pairMap f q) = value u i p q := by
  unfold value
  rw [show (pairMap f q).1 = f q.1 from rfl,show (pairMap f q).2 = f q.2 from rfl,
    refl_label hp hq.1,refl_label hp hq.2]
theorem refl_act (hp : Good f d p) (hx : d (f x) = x) (a : Bool) :
    act (pairMap f p) (f x) a = pairMap f (act p x a) := by
  unfold act
  rw [refl_miss hp hx]
  cases a <;> cases miss p x <;> rfl
theorem good_act (hp : Good f d p) (hx : d (f x) = x) (a : Bool) :
    Good f d (act p x a) := by
  unfold act
  split
  · cases a
    · exact ⟨hx,hp.2⟩
    · exact ⟨hp.1,hx⟩
  · exact hp
end

variable {u : Table} {t : Test} {m : ℕ} {word : ℕ → Bool} {w r : ℝ} {P : Pot → ℝ}

theorem universal (ok : checkU u t m word = true) {i : ℕ} (hi : i < m)
    {p q : Cache ℕ} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (x : ℕ) (b : Bool) :
    validStep u t m i p q x (word i) b = true := by
  let f := code p q x
  let d := decode p q x
  have inv : Good f d p ∧ Good f d q ∧ d (f x) = x := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> simp only [d,f,code] <;> split_ifs <;> norm_num [decode] <;> grind
  obtain ⟨h1,h2,h3⟩ := inv
  have p0 : pairMap f p = (0,1) := by simp [pairMap,f,code,Ne.symm hp]
  have q0 := mt (reflect_eq h2.1 h2.2).mp hq
  have mem : ∀ i, i ∈ names := by decide +kernel
  have g := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp (List.all_eq_true.mp g _ (mem (f q.1))) _ (mem (f q.2))
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  have v := List.all_eq_true.mp (List.all_eq_true.mp (h.resolve_left q0) _ (mem (f x))) b
    (by cases b <;> simp)
  rw [← p0] at v
  change validStep u t m i _ (pairMap f q) _ _ _ = true at v
  unfold validStep advance bill at v
  rw [refl_miss h1 h3,refl_miss h2 h3,refl_act h1 h3,refl_act h2 h3,
      refl_val (good_act h1 h3 _) (good_act h2 h3 _),refl_val h1 h2] at v
  exact v

theorem distinct_act {p : Cache ℕ} (hp : p.1 ≠ p.2) (x : ℕ) (a : Bool) :
    (act p x a).1 ≠ (act p x a).2 := by
  unfold act
  split
  next h =>
    have hm := of_decide_eq_true h
    cases a
    · exact hm.2
    · exact Ne.symm hm.1
  exact hp

theorem upper_bound (ok : checkU u t m word = true) (fit : Sound t w r P false false)
    (hr : 0 ≤ r) {p : Cache ℕ} (hp : p.1 ≠ p.2) {i : ℕ} (hi : i < m) :
    Comp w r (cycleRule word m) i p := by
  obtain ⟨K,hK⟩ := bounded_pot ((0,0)::u.getD i []) P
  refine ⟨hr,K,?_⟩
  intro q xs c hq hc
  have h0 : P (value u i p q) ≤ K := by
    apply hK
    unfold value
    generalize u.getD i [] = l
    simp only [List.getD]
    generalize 3 * label p q.1 + label p q.2 = k
    by_cases hk : k < l.length
    · simp [List.getElem?_eq_getElem hk, List.getElem_mem]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  apply le_trans _ (add_le_add_right h0 _)
  clear h0 hK
  induction hc generalizing p i with
  | nil => simpa [cost] using fit.1 (value u i p _)
  | @step q x xs c b tail ih =>
    have hj : advance m i p x < m := by
      unfold advance
      split
      · exact Nat.mod_lt _ (by omega)
      exact hi
    have h := universal ok hi hp hq x b
    unfold validStep at h
    have g := fit.2 _ _ _ _ (by simp) h
    simp only [Bool.false_eq_true,if_false] at g
    have z := ih (distinct_act hp x (word i)) hj (distinct_act hq x b)
    rw [cost]
    change price w (bill p x (word i)) +
      cost w (cycleRule word m) (advance m i p x) (act p x (word i)) xs ≤ _
    linarith
