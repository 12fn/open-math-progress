import Criterion

namespace Seven

def Improves (A : List L) (x y : L) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, x.1 + y.1 = a.1 + b.1 ∧ a.2 + b.2 < x.2 + y.2

def Normal (A : List L) (s : M) : Prop :=
  ∀ x y : L, ({x} : M) + {y} ≤ s → ¬ Improves A x y

def better (A : List L) (x y a b : L) : Bool :=
  decide (a ∈ A ∧ b ∈ A ∧ x.1 + y.1 = a.1 + b.1 ∧ a.2 + b.2 < x.2 + y.2)

theorem better_sound {A : List L} {x y a b : L} (h : better A x y a b = true) :
    Improves A x y := by
  simp only [better, decide_eq_true_eq] at h
  exact ⟨a,h.1,b,h.2.1,h.2.2⟩

theorem pair_le {x y : L} {s : M} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ({x} : M) + {y} ≤ s := by
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases h : z = x
  · subst z
    simpa [hne, Nat.succ_le_iff] using Multiset.count_pos.mpr hx
  by_cases e : z = y
  · subst z
    simpa [h, Nat.succ_le_iff] using Multiset.count_pos.mpr hy
  simp [h,e]

theorem no_square {x : L} {A : List L} {s : M} (h : Normal A s) (r : Improves A x x) :
    s.count x ≤ 1 := by
  by_contra! hh
  refine h x x (Multiset.le_iff_count.mpr ?_) r
  intro y
  by_cases e : y = x
  · subst y
    simp; omega
  simp [e]

theorem via_chart {A : List L} {c : Chart} {s : M}
    (ok : valid A c = true) (hs : Normal A s)
    (h : ∀ x ∈ s, x ∈ c.free ∨ x ∈ c.bounded)
    (hb : ∀ x ∈ c.bounded, x ∈ A ∧ Improves A x x) : Minimum A s := by
  let f := s.filter (· ∈ c.free)
  let b := s.filter (fun x => x ∉ c.free)
  have eq : f + b = s := Multiset.filter_add_not (· ∈ c.free) s
  have hf : within f c.free := fun _ hx => (Multiset.mem_filter.mp hx).2
  have le : b ≤ (↑c.bounded : M) := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ b
    · obtain ⟨hy,hz⟩ := Multiset.mem_filter.mp hx
      have hg := (h x hy).resolve_left hz
      have sub : b ≤ s := Multiset.filter_le _ _
      exact (Multiset.le_iff_count.mp sub x).trans ((no_square hs (hb x hg).2).trans
        (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hg)))
    · simp [Multiset.count_eq_zero_of_notMem hx]
  exact eq ▸ chart_min ok (fun x hx => (hb x hx).1) hf le

/-- Branch on absence or presence of a letter. For the presence branch
each letter dropped needs a witness that the pair can be improved. -/
inductive Tree where
  | leaf (c : Chart) (squares : List (L × L × L))
  | fork (x : L) (drop : List (L × L × L)) (absent present : Tree)

def without (U : List L) (x : L) : List L := U.filter fun y => y != x
def restrictTo (U : List L) (drop : List (L × L × L)) : List L :=
  U.filter fun y => drop.all fun t => y != t.1

def covers (A U : List L) : Tree → Bool
  | .leaf c sq =>
    (U.all fun x => decide (x ∈ c.free ∨ x ∈ c.bounded)) &&
    (c.bounded.all fun x => decide (x ∈ A) &&
      sq.any fun t => (t.1 == x) && better A x x t.2.1 t.2.2)
  | .fork x drop l r =>
    (drop.all fun t => (t.1 != x) && better A x t.1 t.2.1 t.2.2) &&
    covers A (without U x) l && covers A (restrictTo U drop) r

def checkedLeaves (A : List L) : Tree → Prop
  | .leaf c _ => valid A c = true
  | .fork _ _ l r => checkedLeaves A l ∧ checkedLeaves A r

theorem cover_sound {A U : List L} {tree : Tree} {s : M}
    (ht : checkedLeaves A tree) (ok : covers A U tree = true)
    (hu : within s U) (hn : Normal A s) : Minimum A s := by
  induction tree generalizing U with
  | leaf c sq =>
    simp only [covers, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at ok
    refine via_chart ht hn (fun x hx => ok.1 x (hu x hx)) ?_
    intro x hx
    obtain ⟨h, t, _, _, h'⟩ := ok.2 x hx
    exact ⟨h,better_sound h'⟩
  | fork x drop l r ihl ihr =>
    simp only [covers, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ok
    rw [checkedLeaves] at ht
    by_cases hx : x ∈ s
    · refine ihr ht.2 ok.2 ?_
      intro y hy
      refine List.mem_filter.mpr ⟨hu y hy, List.all_eq_true.mpr ?_⟩
      intro t he
      rw [bne_iff_ne]
      intro eq
      subst y
      have q := ok.1.1 t he
      exact hn _ _ (pair_le hx hy (Ne.symm q.1)) (better_sound q.2)
    · refine ihl ht.1 ok.1.2 ?_
      intro y hy
      exact List.mem_filter.mpr ⟨hu y hy, bne_iff_ne.mpr (fun e => hx (e ▸ hy))⟩

end Seven
