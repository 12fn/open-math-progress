import Majority

namespace Diversity

/-- In digit order 0 to 5 as used in the certificates. -/
inductive Rule
  | a2 | a3 | b1 | b3 | c1 | c2
  deriving DecidableEq

def Allows (D : Domain) (a b c : Nat) : Rule → Prop
  | .a2 => ¬Chain D b a c ∧ ¬Chain D c a b
  | .a3 => ¬Chain D b c a ∧ ¬Chain D c b a
  | .b1 => ¬Chain D b a c ∧ ¬Chain D b c a
  | .b3 => ¬Chain D a c b ∧ ¬Chain D c a b
  | .c1 => ¬Chain D c a b ∧ ¬Chain D c b a
  | .c2 => ¬Chain D a c b ∧ ¬Chain D b c a

abbrev System := Nat → Nat → Nat → Rule

def Follows (S : Names) (D : Domain) (f : System) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → Allows D a b c (f a b c)

/-- Exact local obstruction supplied by the separate finite computation.
    Each six-set may use a completely independent list of rankings. -/
def Obstruction (n s : Nat) : Prop :=
  ∀ f : System, ∃ S ∈ (List.range n).sublistsLen 6,
    ¬ ∃ L : Domain, Valid S L ∧ Follows S L f ∧ s ≤ L.length ∧ (L.map (view S)).Nodup

variable {D L : Domain} {X : Names} {s n : Nat}

private theorem weaken {a b c : Nat} {r : Rule} (inc : L ⊆ D)
    (h : Allows D a b c r) : Allows L a b c r := by
  have aux : ∀ x y z, ¬Chain D x y z → ¬Chain L x y z := by
    rintro x y z no ⟨w,hw,u⟩
    exact no ⟨w,inc hw,u⟩
  cases r <;> exact ⟨aux _ _ _ h.1, aux _ _ _ h.2⟩

theorem give_rules (h : Free X D)
    (id : ∃ r ∈ D, ∀ a ∈ X, ∀ b ∈ X, a < b → r a < r b) :
    ∃ f, Follows X D f := by
  classical
  obtain ⟨r,hr,sorted⟩ := id
  have local_rule : ∀ a b c : Nat, ∃ t : Rule,
      a ∈ X → b ∈ X → c ∈ X → a < b → b < c → Allows D a b c t := by
    intro a b c
    by_cases H : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a < b ∧ b < c
    · obtain ⟨ha,hb,hc,h1,h2⟩ := H
      have pos := h a ha b hb c hc ⟨r,hr,sorted a ha b hb h1,sorted b hb c hc h2⟩
      have neg := h a ha c hc b hb
      by_cases u : Chain D b c a
      · have v := pos u
        by_cases i : Chain D a c b
        · by_cases j : Chain D c b a
          · exact ⟨.a2, fun _ _ _ _ _ => ⟨neg i j,v⟩⟩
          · exact ⟨.c1, fun _ _ _ _ _ => ⟨v,j⟩⟩
        · exact ⟨.b3, fun _ _ _ _ _ => ⟨i,v⟩⟩
      · by_cases i : Chain D a c b
        · by_cases j : Chain D c b a
          · exact ⟨.b1, fun _ _ _ _ _ => ⟨neg i j,u⟩⟩
          · exact ⟨.a3, fun _ _ _ _ _ => ⟨u,j⟩⟩
        · exact ⟨.c2, fun _ _ _ _ _ => ⟨i,u⟩⟩
    · exact ⟨.a2,fun ha hb hc u v => False.elim (H ⟨ha,hb,hc,u,v⟩)⟩
  exact ⟨fun a b c => Classical.choose (local_rule a b c), fun a ha b hb c hc =>
    Classical.choose_spec (local_rule a b c) ha hb hc⟩

private theorem enumerate (nd : X.Nodup) (big : n ≤ X.length)
    {r : Rank} (v : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → r a ≠ r b) :
    ∃ e : Nat → Nat, (∀ i ∈ List.range n, e i ∈ X) ∧
      ∀ i ∈ List.range n, ∀ j ∈ List.range n, i < j → r (e i) < r (e j) := by
  let cmp := fun a b => decide (r a ≤ r b)
  let Y := X.mergeSort cmp
  have perm : Y.Perm X := List.mergeSort_perm _ _
  have nod : Y.Nodup := perm.nodup_iff.mpr nd
  have weak : Y.Pairwise (fun a b => cmp a b = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
  have strict : Y.Pairwise (fun a b => r a < r b) := by
    apply (weak.and (show Y.Pairwise (· ≠ ·) from nod)).imp_of_mem
    intro a b ha hb ab
    exact lt_of_le_of_ne (of_decide_eq_true ab.1) (v a (perm.subset ha) b (perm.subset hb) ab.2)
  have bound : ∀ i ∈ List.range n, i < Y.length := by
    intro i hi
    rw [perm.length_eq]
    exact lt_of_lt_of_le (List.mem_range.mp hi) big
  let e := fun i => if h : i < Y.length then Y[i] else 0
  refine ⟨e,?_,?_⟩
  · intro i hi
    simp only [e,dif_pos (bound i hi)]
    exact perm.subset (List.getElem_mem _)
  · intro i hi j hj ij
    simp only [e,dif_pos (bound i hi),dif_pos (bound j hj)]
    exact List.pairwise_iff_getElem.mp strict _ _ _ _ ij

theorem exclude (obs : Obstruction n s) (hn : 6 ≤ n) (hs : 0 < s)
    (nd : X.Nodup) (big : n ≤ X.length) (v : Valid X D) (h : CD X D) :
    ¬ Abundant X D s := by
  intro abundant
  obtain ⟨A,sub,len,_⟩ := abundant (X.take 6) (List.take_sublist _ _).subset
    (nd.sublist (List.take_sublist _ _)) (by rw [List.length_take, min_eq_left (hn.trans big)])
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil A (show A ≠ [] by intro eq; simp [eq] at len; omega)
  obtain ⟨e,inside,sorted⟩ := enumerate nd big (v r (sub hr))
  let Y := List.range n
  let red := fun w : Rank => w ∘ e
  let E := D.map red
  have inject : ∀ i ∈ Y, ∀ j ∈ Y, e i = e j → i = j := by
    intro i hi j hj eq
    rcases Nat.lt_trichotomy i j with lt|eq'|gt
    · have := sorted i hi j hj lt
      rw [eq] at this
      omega
    · exact eq'
    · have := sorted j hj i hi gt
      rw [eq] at this
      omega
  have back : ∀ i j k, Chain E i j k → Chain D (e i) (e j) (e k) := by
    rintro i j k ⟨u,hu,t⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    exact ⟨w,hw,t⟩
  have free : Free Y E := by
    intro a ha b hb c hc u t p
    exact no_rotations h _ (inside a ha) _ (inside b hb) _ (inside c hc)
      (back _ _ _ u) (back _ _ _ t) (back _ _ _ p)
  obtain ⟨f,fits⟩ := give_rules free ⟨red r, List.mem_map.mpr ⟨r,sub hr,rfl⟩,sorted⟩
  obtain ⟨S,mem,bad⟩ := obs f
  obtain ⟨sublist,six⟩ := List.mem_sublistsLen.mp mem
  have st : S ⊆ Y := sublist.subset
  have incl : S.map e ⊆ X := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inside i (st hi)
  have unique := (List.nodup_range.sublist sublist).map_on
    (f := e) (fun i hi j hj => inject i (st hi) j (st hj))
  obtain ⟨L,inc,long,good⟩ := abundant _ incl unique (by simpa using six)
  apply bad
  refine ⟨L.map red,?_,?_,by simpa,?_⟩
  · intro u hu i hi j hj ne
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    exact v w (inc hw) _ (inside _ (st hi)) _ (inside _ (st hj))
      (fun eq => ne (inject _ (st hi) _ (st hj) eq))
  · intro a ha b hb c hc ab bc
    exact weaken (List.map_subset red inc) (fits a (st ha) b (st hb) c (st hc) ab bc)
  · rw [List.map_map]
    have same : view S ∘ red = view (S.map e) := by
      funext w
      simp [view,red,List.map_map,Function.comp_def]
    rw [same]
    exact good

theorem cutoffs (o8 : Obstruction 8 42) (o9 : Obstruction 9 40)
    (nd : X.Nodup) (v : Valid X D) (h : CD X D) :
    (8 ≤ X.length → ¬Abundant X D 42) ∧
    (9 ≤ X.length → ¬Abundant X D 40 ∧ ¬Abundant X D 41) := by
  refine ⟨fun b => exclude o8 (by decide) (by decide) nd b v h,fun b => ?_⟩
  have no := exclude o9 (by decide) (by decide) nd b v h
  refine ⟨no,fun more => no ?_⟩
  intro S sub nod len
  obtain ⟨L,inc,long,good⟩ := more S sub nod len
  exact ⟨L,inc,by omega,good⟩

#print axioms cutoffs
end Diversity
