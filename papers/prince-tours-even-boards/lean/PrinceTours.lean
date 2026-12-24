import Mathlib

/-!
# Closed tours of the `k`-prince on the `2n x 2n` board

The `k`-prince moves from the cell `(x, y)` to the cell `(u, v)` if and only if
`|x - u| + |y - v| = k` (exactly `k`). This file proves, for all `n ≥ 1` and all `k`:

**the `k`-prince has a closed tour of the `2n x 2n` board if and only if `k` is odd and
`k ≤ 2n - 1`.**

The question for the "if" part is the open problem in L. Mella, *A solution to the 7-prince's
tour problem*, Bull. ICA 101 (2024), 35-38, arXiv 2307.16868: "Does there exist a closed kP's tour
over a 2n x 2n chessboard for every odd integer k <= 2n - 1?"

## The statements (proved at the end of the file)

```
def cellDist {m : ℕ} (c d : Fin m × Fin m) : ℤ :=
  |((c.1 : ℕ) : ℤ) - ((d.1 : ℕ) : ℤ)| + |((c.2 : ℕ) : ℤ) - ((d.2 : ℕ) : ℤ)|

structure IsClosedTour (k m : ℕ) (t : ℕ → Fin m × Fin m) : Prop where
  closed : t (m * m) = t 0
  once : ∀ c : Fin m × Fin m, ∃! i, i < m * m ∧ t i = c
  step : ∀ i < m * m, cellDist (t i) (t (i + 1)) = k

theorem prince_closed_tour_iff (n k : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → Fin (2 * n) × Fin (2 * n), IsClosedTour k (2 * n) t) ↔ Odd k ∧ k ≤ 2 * n - 1

-- `princeGraph k m`: `Adj c d` means `c ≠ d ∧ cellDist c d = k`
theorem princeGraph_isHamiltonian_iff (n k : ℕ) (hn : 1 ≤ n) :
    (princeGraph k (2 * n)).IsHamiltonian ↔ Odd k ∧ k ≤ 2 * n - 1

theorem mella_open_problem :
    ∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
      ∃ t : ℕ → Fin (2 * n) × Fin (2 * n), IsClosedTour k (2 * n) t
```

Remarks on the statements.
* `2 * n - 1` is subtraction in `ℕ`; because of `1 ≤ n` it is the true value.
* Small boards: for `n = 1`, `k = 1` the board has 4 cells and the tour goes round the four cells.
  Mathlib calls a graph with one vertex Hamiltonian by convention, and a Hamiltonian cycle has at
  least 3 vertices; both play no role here, since the board has `(2n)^2 ≥ 4` cells.
* Correspondence with the formal version of the paper by Google DeepMind (repository
  `formal-papers-2023`, folder `arxiv/2307.16868`, file `AsymptoticTour.lean`). There
  `princesTourOpenProblem` says: for all `n k : ℕ`, `1 ≤ n → Odd k → k ≤ 2 * n - 1 →` the graph
  `princeGraph k (squareBoard (2 * n))` has a closed tour sequence, that is, a sequence that
  contains every cell, with adjacent neighbours and an adjacent last and first cell. This is the
  statement `mella_open_problem` below. The definitions of boards and tours have another form there,
  and the two versions were not compiled together.

## The proof

* `HC.switch`: two disjoint cycles, an edge of each and two cross edges give one cycle.
* `frame_HC`: the boundary cells of the board fall into `gcd (k, 4m)` cycles (steps of `k` along the
  boundary).
* `tight_board`: an explicit tour of the board of side `k + 1`, `k ≥ 3`.
* `Inv.step`: a tour of the board of side `m - 1` and the frame cycles around it are joined. The
  invariant `Inv` only asks for the `k` edges `(m - i, m), (m, m - k + i)`, `1 ≤ i ≤ k`, at the upper
  right corner of the board `{0, ..., m}^2`; the board is turned by a half turn in each step.
* `Inv.one`: for `k = 1` the induction starts with the `2 x 2` board, which is a single frame.
-/

set_option linter.unnecessarySeqFocus false

namespace PrinceTours

/-! ## Definitions -/

/-- The 1-norm distance of two cells of the `m x m` board, computed in `ℤ`. -/
def cellDist {m : ℕ} (c d : Fin m × Fin m) : ℤ :=
  |((c.1 : ℕ) : ℤ) - ((d.1 : ℕ) : ℤ)| + |((c.2 : ℕ) : ℤ) - ((d.2 : ℕ) : ℤ)|

/-- The graph of the `k`-prince on the `m x m` board: two different cells `(x, y)`, `(u, v)` are
joined if and only if `|x - u| + |y - v| = k`. (`c ≠ d` only matters for `k = 0`.) -/
def princeGraph (k m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj c d := c ≠ d ∧ cellDist c d = k
  symm := ⟨fun c d h => ⟨h.1.symm, by
    have := h.2; unfold cellDist at *; rw [abs_sub_comm, abs_sub_comm (_ : ℤ) ((c.2 : ℕ) : ℤ)]
    exact this⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A closed tour of the `k`-prince on the `m x m` board, as a sequence of cells
`t 0, t 1, ..., t (m * m) = t 0`: every cell is `t i` for exactly one `i < m * m`, and each
of the `m * m` steps `t i → t (i + 1)`, the closing one too, has 1-norm length exactly `k`.
(Values `t i` with `i > m * m` play no role.) -/
structure IsClosedTour (k m : ℕ) (t : ℕ → Fin m × Fin m) : Prop where
  closed : t (m * m) = t 0
  once : ∀ c : Fin m × Fin m, ∃! i, i < m * m ∧ t i = c
  step : ∀ i < m * m, cellDist (t i) (t (i + 1)) = k

/-! ## The only-if direction -/

/-- A Hamiltonian cycle of the prince graph, read as a sequence, is a closed tour. -/
lemma exists_tour_of_isHamiltonian {k m : ℕ} (hm : 2 ≤ m) (h : (princeGraph k m).IsHamiltonian) :
    ∃ t, IsClosedTour k m t := by
  have hc : Fintype.card (Fin m × Fin m) = m * m := by simp
  have hmm : 4 ≤ m * m := Nat.mul_le_mul hm hm
  obtain ⟨a, p, hp⟩ := h (by omega)
  have hl : p.length = m * m := by rw [hp.length_eq, hc]
  refine ⟨fun i => p.getVert i, ?_, ?_, ?_⟩
  · simp [← hl]
  · intro c
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hp.mem_support c)
    have hinj := hp.isCycle.getVert_injOn'
    have key : ∃ j < m * m, p.getVert j = c := by
      rcases Nat.lt_or_ge i (m * m) with h | h
      · exact ⟨i, h, hi⟩
      · refine ⟨0, by omega, ?_⟩
        have : i = p.length := by omega
        rw [this, SimpleGraph.Walk.getVert_length] at hi
        simpa using hi
    obtain ⟨j, hj, hjc⟩ := key
    refine ⟨j, ⟨hj, hjc⟩, ?_⟩
    rintro j' ⟨hj', hjc'⟩
    apply hinj
    · simp only [Set.mem_ofPred_eq]; omega
    · simp only [Set.mem_ofPred_eq]; omega
    · exact hjc'.trans hjc.symm
  · intro i hi
    exact (p.adj_getVert_succ (by omega)).2

/-- The only-if direction: a closed tour on the `2n x 2n` board forces `k` odd and `k ≤ 2n - 1`. -/
lemma IsClosedTour.odd_and_le {k n : ℕ} (hn : 1 ≤ n) {t : ℕ → Fin (2 * n) × Fin (2 * n)}
    (h : IsClosedTour k (2 * n) t) : Odd k ∧ k ≤ 2 * n - 1 := by
  have hodd : Odd k := by
    by_contra hk
    rw [Nat.not_odd_iff_even] at hk
    obtain ⟨r, hr⟩ := hk
    have par : ∀ i ≤ 2 * n * (2 * n),
        (((t i).1 : ℕ) + ((t i).2 : ℕ)) % 2 = (((t 0).1 : ℕ) + ((t 0).2 : ℕ)) % 2 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := h.step i (by omega)
        unfold cellDist at h2
        rw [← h1]
        rcases abs_cases ((((t i).1 : ℕ) : ℤ) - (((t (i + 1)).1 : ℕ) : ℤ)) with h3 | h3 <;>
        rcases abs_cases ((((t i).2 : ℕ) : ℤ) - (((t (i + 1)).2 : ℕ) : ℤ)) with h4 | h4 <;>
        omega
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := h.once (⟨0, by omega⟩, ⟨0, by omega⟩)
    obtain ⟨j, ⟨hj, hj'⟩, _⟩ := h.once (⟨0, by omega⟩, ⟨1, by omega⟩)
    have e1 := par i hi.le
    have e2 := par j hj.le
    rw [hi'] at e1
    rw [hj'] at e2
    simp only at e1 e2
    omega
  refine ⟨hodd, ?_⟩
  obtain ⟨i, ⟨hi, hi'⟩, _⟩ := h.once (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have h2 := h.step i hi
  rw [hi'] at h2
  unfold cellDist at h2
  have h3 := (t (i + 1)).1.isLt
  have h4 := (t (i + 1)).2.isLt
  obtain ⟨r, hr⟩ := hodd
  simp only at h2
  rcases abs_cases (((n - 1 : ℕ) : ℤ) - (((t (i + 1)).1 : ℕ) : ℤ)) with h5 | h5 <;>
  rcases abs_cases (((n - 1 : ℕ) : ℤ) - (((t (i + 1)).2 : ℕ) : ℤ)) with h6 | h6 <;>
  omega

/-! ## Hamiltonian paths and cycles with required edges; the switch lemma -/

section Core

variable {V W : Type*} {R : V → V → Prop}

/-- The list of edges (unordered pairs of neighbours) of a list of vertices. -/
def pe : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: l => s(a, b) :: pe (b :: l)

@[simp] lemma pe_nil : pe ([] : List V) = [] := rfl
@[simp] lemma pe_single (a : V) : pe [a] = [] := rfl
@[simp] lemma pe_cons_cons (a b : V) (l : List V) : pe (a :: b :: l) = s(a, b) :: pe (b :: l) := rfl

lemma pe_append (l : List V) (a b : V) (l' : List V) :
    pe (l ++ a :: b :: l') = pe (l ++ [a]) ++ s(a, b) :: pe (b :: l') := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l => simpa using ih

lemma pe_split {e : Sym2 V} : ∀ {l : List V}, e ∈ pe l →
    ∃ A a b B, l = A ++ a :: b :: B ∧ e = s(a, b)
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: l, h => by
    rw [pe_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨[], x, y, l, rfl, h⟩
    · obtain ⟨A, a, b, B, h1, h2⟩ := pe_split h
      exact ⟨x :: A, a, b, B, by simp [h1], h2⟩

lemma pe_reverse (l : List V) : pe l.reverse = (pe l).reverse := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      have := pe_append l.reverse y x []
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        pe_cons_cons] at ih ⊢
      rw [this, ih, Sym2.eq_swap]
      simp

lemma pe_map (f : V → W) : ∀ l : List V, pe (l.map f) = (pe l).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simpa using pe_map f (b :: l)

/-- `HP R S F u v`: there is an `R`-path from `u` to `v` which visits each vertex of the set `S`
exactly once and no other vertex, and whose edges include all of `F`. -/
def HP (R : V → V → Prop) (S : Set V) (F : Set (Sym2 V)) (u v : V) : Prop :=
  ∃ l : List V, l.IsChain R ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.head? = some u ∧
    l.getLast? = some v ∧ ∀ e ∈ F, e ∈ pe l

/-- `HC R S F`: there is a cyclic `R`-tour of the set `S` whose edges include all of `F`
(a path through `S` whose last vertex is joined to its first vertex). -/
def HC (R : V → V → Prop) (S : Set V) (F : Set (Sym2 V)) : Prop :=
  ∃ u v E, HP R S E u v ∧ R v u ∧ F ⊆ insert s(u, v) E

lemma HP.single (a : V) : HP R {a} ∅ a a :=
  ⟨[a], by simp⟩

lemma HP.mono {S S' : Set V} {F F' : Set (Sym2 V)} {u v : V} (h : HP R S F u v)
    (hS : S = S') (hF : F' ⊆ F) : HP R S' F' u v := by
  subst hS
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨l, h1, h2, h3, h4, h5, fun e he => h6 e (hF he)⟩

lemma HP.reverse (hR : ∀ a b, R a b → R b a) {S : Set V} {F : Set (Sym2 V)} {u v : V}
    (h : HP R S F u v) : HP R S F v u := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.reverse, ?_, by simpa, by simpa, by simpa, by simpa, ?_⟩
  · rw [List.isChain_reverse]
    exact h1.imp fun a b => hR a b
  · intro e he
    rw [pe_reverse]; simpa using h6 e he

lemma HP.append {S S' : Set V} {F F' : Set (Sym2 V)} {u v u' v' : V}
    (h : HP R S F u v) (h' : HP R S' F' u' v') (hv : R v u') (hd : ∀ x ∈ S, x ∉ S') :
    HP R (S ∪ S') (insert s(v, u') (F ∪ F')) u v' := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨l', h1', h2', h3', h4', h5', h6'⟩ := h'
  obtain ⟨A, rfl⟩ : ∃ A, l = A ++ [v] := by
    rw [List.getLast?_eq_some_iff] at h5; exact h5
  obtain ⟨B, rfl⟩ : ∃ B, l' = u' :: B := by
    rw [List.head?_eq_some_iff] at h4'; exact h4'
  have hp := pe_append A v u' B
  refine ⟨A ++ v :: u' :: B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := List.IsChain.append h1 h1' (by simpa using hv)
    simpa using this
  · have := List.Nodup.append h2 h2' (fun x hx hx' => hd x ((h3 x).1 hx) ((h3' x).1 hx'))
    simpa using this
  · intro x
    have := h3 x; have := h3' x
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union] at *
    tauto
  · cases A <;> simpa using h4
  · rw [List.getLast?_append]; simpa using h5'
  · intro e he
    rw [hp]
    simp only [Set.mem_insert_iff, Set.mem_union, List.mem_append, List.mem_cons] at *
    rcases he with he | he | he
    · tauto
    · exact Or.inl (h6 e he)
    · exact Or.inr (Or.inr (h6' e he))

lemma HP.map {R' : W → W → Prop} (f : V → W) {S : Set V} {F : Set (Sym2 V)} {u v : V}
    (h : HP R S F u v) (hf : Set.InjOn f S) (hR : ∀ a ∈ S, ∀ b ∈ S, R a b → R' (f a) (f b)) :
    HP R' (f '' S) (Sym2.map f '' F) (f u) (f v) := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.map f, ?_, ?_, ?_, by simp [h4], by simp [h5], ?_⟩
  · rw [List.isChain_map]
    exact h1.imp_of_mem_imp fun a b ha hb => hR a ((h3 a).1 ha) b ((h3 b).1 hb)
  · exact List.Nodup.map_on (fun a ha b hb => hf ((h3 a).1 ha) ((h3 b).1 hb)) h2
  · intro x; simp [h3]
  · rintro e ⟨e', he', rfl⟩
    rw [pe_map]
    exact List.mem_map_of_mem (h6 e' he')

lemma pe_range (f : ℕ → V) (L : ℕ) {t : ℕ} (ht : t < L) :
    s(f t, f (t + 1)) ∈ pe ((List.range (L + 1)).map f) := by
  induction L with
  | zero => omega
  | succ L ih =>
    have h1 : (List.range (L + 1 + 1)).map f
        = (List.range L).map f ++ f L :: f (L + 1) :: [] := by
      simp [List.range_succ]
    have h2 : (List.range (L + 1)).map f = (List.range L).map f ++ [f L] := by
      simp [List.range_succ]
    rw [h1, pe_append, ← h2]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
    · exact List.mem_append_left _ (ih h)
    · subst h; simp

/-- A path given by a function on `0, ..., L`. -/
lemma HP.ofFun (f : ℕ → V) (L : ℕ) (hf : Set.InjOn f (Set.Iic L))
    (hR : ∀ t < L, R (f t) (f (t + 1))) :
    HP R (f '' Set.Iic L) {e | ∃ t < L, e = s(f t, f (t + 1))} (f 0) (f L) := by
  refine ⟨(List.range (L + 1)).map f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_range] at hi
    simpa using hR i (by omega)
  · refine List.Nodup.map_on (fun a ha b hb => hf ?_ ?_) List.nodup_range
    · simpa using Nat.lt_succ_iff.1 (List.mem_range.1 ha)
    · simpa using Nat.lt_succ_iff.1 (List.mem_range.1 hb)
  · intro x; simp
  · simp [List.range_succ_eq_map]
  · simp [List.range_succ]
  · rintro e ⟨t, ht, rfl⟩; exact pe_range f L ht

lemma HC.mono {S S' : Set V} {F F' : Set (Sym2 V)} (h : HC R S F)
    (hS : S = S') (hF : F' ⊆ F) : HC R S' F' := by
  obtain ⟨u, v, E, h1, h2, h3⟩ := h
  exact ⟨u, v, E, h1.mono hS le_rfl, h2, hF.trans h3⟩

lemma HC.map {R' : W → W → Prop} (f : V → W) {S : Set V} {F : Set (Sym2 V)}
    (h : HC R S F) (hf : Set.InjOn f S) (hR : ∀ a ∈ S, ∀ b ∈ S, R a b → R' (f a) (f b)) :
    HC R' (f '' S) (Sym2.map f '' F) := by
  obtain ⟨u, v, E, h1, h2, h3⟩ := h
  have hu : u ∈ S := by
    obtain ⟨l, _, _, h, h', _⟩ := h1
    exact (h u).1 (List.mem_of_mem_head? h')
  have hv : v ∈ S := by
    obtain ⟨l, _, _, h, _, h', _⟩ := h1
    exact (h v).1 (List.mem_of_getLast? h')
  refine ⟨f u, f v, _, h1.map f hf hR, hR v hv u hu h2, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  rcases h3 he with h | h
  · subst h; exact Or.inl rfl
  · exact Or.inr ⟨e, h, rfl⟩

/-- A cycle can be cut open at each of its edges; the other edges stay. -/
lemma HC.cut (hR : ∀ a b, R a b → R b a) {S : Set V} {F : Set (Sym2 V)} (h : HC R S F)
    {a b : V} (hab : s(a, b) ∈ F) : HP R S (F \ {s(a, b)}) a b := by
  obtain ⟨u, v, E, h1, h2, h3⟩ := h
  by_cases he : s(a, b) = s(u, v)
  · have h4 : F \ {s(a, b)} ⊆ E := by
      rintro e ⟨h5, h6⟩
      rcases h3 h5 with h7 | h7
      · exact absurd (h7.trans he.symm) h6
      · exact h7
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.mono rfl h4
    · exact (h1.reverse hR).mono rfl h4
  · have hE : s(a, b) ∈ E := (h3 hab).resolve_left he
    obtain ⟨l, h4, h5, h6, h7, h8, h9⟩ := h1
    obtain ⟨A, c, d, B, rfl, hcd⟩ := pe_split (h9 _ hE)
    have hp := pe_append A c d B
    -- the two pieces
    have e1 : A ++ c :: d :: B = (A ++ [c]) ++ (d :: B) := by simp
    have k1 : HP R {x | x ∈ A ++ [c]} {e | e ∈ pe (A ++ [c])} u c := by
      refine ⟨A ++ [c], ?_, ?_, fun x => Iff.rfl, ?_, by simp, fun e he => he⟩
      · rw [e1] at h4; exact h4.left_of_append
      · rw [e1] at h5; exact h5.of_append_left
      · cases A <;> simpa using h7
    have k2 : HP R {x | x ∈ d :: B} {e | e ∈ pe (d :: B)} d v := by
      refine ⟨d :: B, ?_, ?_, fun x => Iff.rfl, by simp, ?_, fun e he => he⟩
      · rw [e1] at h4; exact h4.right_of_append
      · rw [e1] at h5; exact h5.of_append_right
      · rw [e1, List.getLast?_append_of_ne_nil _ (by simp)] at h8; exact h8
    have k3 := k2.append k1 h2 (by
      intro x hx hx'
      rw [e1, List.nodup_append] at h5
      exact h5.2.2 x hx' x hx rfl)
    have k4 : HP R S (F \ {s(a, b)}) d c := by
      refine k3.mono ?_ ?_
      · ext x
        rw [← h6 x, e1]
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
        tauto
      · rintro e ⟨h10, h11⟩
        rcases h3 h10 with h12 | h12
        · left; rw [h12, Sym2.eq_swap]
        · have := h9 e h12
          rw [hp, List.mem_append, List.mem_cons] at this
          rcases this with h | h | h
          · exact Or.inr (Or.inr h)
          · exact absurd (h.trans hcd.symm) h11
          · exact Or.inr (Or.inl h)
    rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k4.reverse hR
    · exact k4

/-- The ends of a required edge belong to the cycle. -/
lemma HC.mem_of_edge {S : Set V} {F : Set (Sym2 V)} (h : HC R S F) {a b : V}
    (hab : s(a, b) ∈ F) : a ∈ S := by
  obtain ⟨p, q, E, ⟨l, l1, l2, l3, l4, l5, l6⟩, _, h3⟩ := h
  rcases h3 hab with h | h
  · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact (l3 _).1 (List.mem_of_mem_head? l4)
    · rw [h]; exact (l3 _).1 (List.mem_of_getLast? l5)
  · obtain ⟨A, x, y, B, r1, r2⟩ := pe_split (l6 _ h)
    rw [← l3, r1]
    rcases Sym2.eq_iff.1 r2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

/-- **Switch lemma** (Lemma 6). Two disjoint cycles, an edge `uv` of the first and an edge `u'v'`
of the second, and two cross edges `uu'`, `vv'`: there is one cycle through all vertices of both,
and it keeps all the other (required) edges. -/
lemma HC.switch (hR : ∀ a b, R a b → R b a) {S S' : Set V} {F F' : Set (Sym2 V)}
    (h : HC R S F) (h' : HC R S' F') (hd : ∀ x ∈ S, x ∉ S') {u v u' v' : V}
    (huv : s(u, v) ∈ F) (huv' : s(u', v') ∈ F') (h1 : R u u') (h2 : R v v') :
    HC R (S ∪ S') (F \ {s(u, v)} ∪ F' \ {s(u', v')}) := by
  have k1 := h.cut hR huv
  have k2 := (h'.cut hR huv').reverse hR
  refine ⟨u, u', _, k1.append k2 h2 hd, hR _ _ h1, ?_⟩
  exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)

/-- Repeated switches: `g` disjoint cycles `C 1, ..., C g` are joined one after the other to a
cycle through `S`, the `i`-th one at the edge `u' i, v' i` of the first cycle. -/
lemma HC.merge (hR : ∀ a b, R a b → R b a) {S : Set V} {F : Set (Sym2 V)} (h : HC R S F)
    (g : ℕ) (C : ℕ → Set V) (E : ℕ → Set (Sym2 V)) (u v u' v' : ℕ → V)
    (hC : ∀ i, 1 ≤ i → i ≤ g → HC R (C i) (E i))
    (hSC : ∀ i, 1 ≤ i → i ≤ g → ∀ x ∈ S, x ∉ C i)
    (hCC : ∀ i j, 1 ≤ i → i < j → j ≤ g → ∀ x ∈ C i, x ∉ C j)
    (huv : ∀ i, 1 ≤ i → i ≤ g → s(u i, v i) ∈ E i)
    (huv' : ∀ i, 1 ≤ i → i ≤ g → s(u' i, v' i) ∈ F)
    (hne : ∀ i j, 1 ≤ i → i < j → j ≤ g → s(u' i, v' i) ≠ s(u' j, v' j))
    (h1 : ∀ i, 1 ≤ i → i ≤ g → R (u i) (u' i))
    (h2 : ∀ i, 1 ≤ i → i ≤ g → R (v i) (v' i)) :
    HC R (S ∪ {x | ∃ i, 1 ≤ i ∧ i ≤ g ∧ x ∈ C i})
      ({e | e ∈ F ∧ ∀ i, 1 ≤ i → i ≤ g → e ≠ s(u' i, v' i)} ∪
        {e | ∃ i, 1 ≤ i ∧ i ≤ g ∧ e ∈ E i ∧ e ≠ s(u i, v i)}) := by
  induction g with
  | zero =>
    refine h.mono ?_ ?_
    · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · exact Or.inl
      · rintro (h | ⟨i, h, h', _⟩)
        · exact h
        · omega
    · rintro e (h | ⟨i, h, h', _⟩)
      · exact h.1
      · omega
  | succ g ih =>
    have ih' := ih (fun i a b => hC i a (by omega)) (fun i a b => hSC i a (by omega))
      (fun i j a b c => hCC i j a b (by omega)) (fun i a b => huv i a (by omega))
      (fun i a b => huv' i a (by omega)) (fun i j a b c => hne i j a b (by omega))
      (fun i a b => h1 i a (by omega)) (fun i a b => h2 i a (by omega))
    have key := HC.switch hR (hC (g + 1) (by omega) le_rfl) ih' (u := u (g + 1)) (v := v (g + 1))
      (u' := u' (g + 1)) (v' := v' (g + 1)) (by
        rintro x hx (h3 | ⟨i, h3, h4, h5⟩)
        · exact hSC (g + 1) (by omega) le_rfl x h3 hx
        · exact hCC i (g + 1) h3 (by omega) le_rfl x h5 hx)
      (huv _ (by omega) le_rfl)
      (Or.inl ⟨huv' _ (by omega) le_rfl, fun i a b => (hne i (g + 1) a (by omega) le_rfl).symm⟩)
      (h1 _ (by omega) le_rfl) (h2 _ (by omega) le_rfl)
    refine key.mono ?_ ?_
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h | h | ⟨i, a, b, c⟩)
        · exact Or.inr ⟨g + 1, by omega, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, a, by omega, c⟩
      · rintro (h | ⟨i, a, b, c⟩)
        · exact Or.inr (Or.inl h)
        · rcases Nat.lt_or_ge i (g + 1) with hi | hi
          · exact Or.inr (Or.inr ⟨i, a, by omega, c⟩)
          · obtain rfl : i = g + 1 := by omega
            exact Or.inl c
    · rintro e (⟨a, b⟩ | ⟨i, a, b, c, d⟩)
      · exact Or.inr ⟨Or.inl ⟨a, fun i p q => b i p (by omega)⟩, b (g + 1) (by omega) le_rfl⟩
      · rcases Nat.lt_or_ge i (g + 1) with hi | hi
        · by_cases hx : e = s(u' (g + 1), v' (g + 1))
          · -- an edge of a cycle `C i` is not an edge of the first cycle
            exact absurd ((hC i a (by omega)).mem_of_edge (hx ▸ c))
              (hSC i a (by omega) _ (h.mem_of_edge (huv' (g + 1) (by omega) le_rfl)))
          · exact Or.inr ⟨Or.inr ⟨i, a, by omega, c, d⟩, hx⟩
        · obtain rfl : i = g + 1 := by omega
          exact Or.inl ⟨c, d⟩

end Core

/-! ## From cells in `ℤ x ℤ` to the graph -/

/-- The move of the `k`-prince on `ℤ x ℤ`. -/
def Mv (k : ℤ) (c d : ℤ × ℤ) : Prop := |c.1 - d.1| + |c.2 - d.2| = k

lemma Mv.symm {k : ℤ} (c d : ℤ × ℤ) (h : Mv k c d) : Mv k d c := by
  unfold Mv at *; rw [abs_sub_comm, abs_sub_comm d.2]; exact h

/-- The board `{0, ..., m}^2`, of side `m + 1`. -/
def Board (m : ℤ) : Set (ℤ × ℤ) := {c | 0 ≤ c.1 ∧ c.1 ≤ m ∧ 0 ≤ c.2 ∧ c.2 ≤ m}

/-- A cyclic tour in the sense of `HC` of all vertices of a graph makes it Hamiltonian. -/
lemma isHamiltonian_of_HC {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hc : 3 ≤ Fintype.card α) {F : Set (Sym2 α)} (h : HC G.Adj Set.univ F) :
    G.IsHamiltonian := by
  intro _
  obtain ⟨u, v, E, ⟨l, h1, h2, h3, h4, h5, -⟩, h6, -⟩ := h
  have hne : l ≠ [] := by rintro rfl; simp at h4
  have hu : l.head hne = u := by rw [List.head?_eq_some_head hne] at h4; simpa using h4
  have hv : l.getLast hne = v := by rw [List.getLast?_eq_some_getLast hne] at h5; simpa using h5
  subst hu hv
  let p := SimpleGraph.Walk.ofSupport l hne h1
  have hs : p.support = l := SimpleGraph.Walk.support_ofSupport hne h1
  have hll : l.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup h2]
    have : l.toFinset = Finset.univ := by ext x; simp [h3]
    rw [this, Finset.card_univ]
  have hpl : p.length + 1 = Fintype.card α := by
    rw [← SimpleGraph.Walk.length_support, hs, hll]
  have hpath : p.IsPath := by rw [SimpleGraph.Walk.isPath_def, hs]; exact h2
  refine ⟨_, SimpleGraph.Walk.cons h6 p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simpa using hpl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨by simpa using hpath, ?_⟩
  rw [SimpleGraph.Walk.length_cons]; omega

/-- A cyclic tour of the board `{0, ..., m - 1}^2` in `ℤ x ℤ` gives a Hamiltonian cycle of the
prince graph. -/
lemma isHamiltonian_of_board {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {F : Set (Sym2 (ℤ × ℤ))}
    (h : HC (Mv k) (Board (m - 1)) F) : (princeGraph k m).IsHamiltonian := by
  have hmm : 4 ≤ m * m := Nat.mul_le_mul hm hm
  let f : ℤ × ℤ → Fin m × Fin m := fun c =>
    (⟨c.1.toNat % m, Nat.mod_lt _ (by omega)⟩, ⟨c.2.toNat % m, Nat.mod_lt _ (by omega)⟩)
  have f1 : ∀ c ∈ Board ((m : ℤ) - 1), (((f c).1 : ℕ) : ℤ) = c.1 ∧ (((f c).2 : ℕ) : ℤ) = c.2 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    have e1 : x.toNat % m = x.toNat := Nat.mod_eq_of_lt (by omega)
    have e2 : y.toNat % m = y.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [f, e1, e2]; omega
  have key := h.map (R' := (princeGraph k m).Adj) f (by
      intro c hc d hd hcd
      have := f1 c hc; have := f1 d hd
      rw [hcd] at *
      exact Prod.ext (by omega) (by omega)) (by
      intro c hc d hd hcd
      have h1 := f1 c hc
      have h2 := f1 d hd
      have h3 : cellDist (f c) (f d) = k := by
        unfold cellDist; rw [h1.1, h1.2, h2.1, h2.2]; exact hcd
      refine ⟨fun he => ?_, h3⟩
      rw [he] at h3
      simp [cellDist] at h3
      omega)
  refine isHamiltonian_of_HC (by simpa using by omega) (key.mono (S' := Set.univ) ?_ le_rfl)
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  have hb : (((x : ℕ) : ℤ), ((y : ℕ) : ℤ)) ∈ Board ((m : ℤ) - 1) := by
    have := x.isLt; have := y.isLt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  refine ⟨_, hb, ?_⟩
  have := f1 _ hb
  exact Prod.ext (Fin.ext (by simpa using this.1)) (Fin.ext (by simpa using this.2))

/-! ## The frame of the board `{0, ..., m}^2` (Lemma 5) -/

/-- The cell number `p` of the frame of `{0, ..., m}^2`, counted anticlockwise from `(0, 0)`;
`p` counts modulo `4 * m`. -/
def fpos (m p : ℤ) : ℤ × ℤ :=
  if p % (4 * m) < m then (p % (4 * m), 0)
  else if p % (4 * m) < 2 * m then (m, p % (4 * m) - m)
  else if p % (4 * m) < 3 * m then (3 * m - p % (4 * m), m)
  else (0, 4 * m - p % (4 * m))

/-- `fpos` for a number in the range `0, ..., 4 * m - 1`. -/
lemma fpos_of_lt {m p : ℤ} (h0 : 0 ≤ p) (h1 : p < 4 * m) :
    fpos m p = if p < m then (p, 0) else if p < 2 * m then (m, p - m)
      else if p < 3 * m then (3 * m - p, m) else (0, 4 * m - p) := by
  unfold fpos; rw [Int.emod_eq_of_lt h0 h1]

lemma fpos_add_mul (m p q : ℤ) : fpos m (p + 4 * m * q) = fpos m p := by
  unfold fpos; rw [Int.add_mul_emod_self_left]

lemma fpos_inj {m p q : ℤ} (hm : 1 ≤ m) (h : fpos m p = fpos m q) : 4 * m ∣ p - q := by
  have h1 := Int.emod_nonneg p (show 4 * m ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos p (show 0 < 4 * m by omega)
  have h3 := Int.emod_nonneg q (show 4 * m ≠ 0 by omega)
  have h4 := Int.emod_lt_of_pos q (show 0 < 4 * m by omega)
  apply Int.ModEq.dvd
  change q % (4 * m) = p % (4 * m)
  unfold fpos at h
  generalize p % (4 * m) = r at *
  generalize q % (4 * m) = s at *
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- `k` steps along the frame have 1-norm length `k`, for `k ≤ m`. -/
lemma fpos_step {m k : ℤ} (hk : 1 ≤ k) (hkm : k ≤ m) (p : ℤ) :
    Mv k (fpos m p) (fpos m (p + k)) := by
  have h1 := Int.emod_nonneg p (show 4 * m ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos p (show 0 < 4 * m by omega)
  have h3 : (p + k) % (4 * m) = p % (4 * m) + k ∨
      (p + k) % (4 * m) = p % (4 * m) + k - 4 * m := by
    have e : (p + k) % (4 * m) = (p % (4 * m) + k) % (4 * m) := by simp
    rw [e]
    rcases lt_or_ge (p % (4 * m) + k) (4 * m) with h | h
    · left; exact Int.emod_eq_of_lt (by omega) h
    · right
      rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have h5 := Int.emod_nonneg (p + k) (show 4 * m ≠ 0 by omega)
  unfold fpos Mv
  generalize (p + k) % (4 * m) = s at *
  generalize p % (4 * m) = r at *
  split_ifs <;> simp only <;>
  first
  | omega
  | (rw [abs_eq_max_neg, abs_eq_max_neg]; omega)

/-- The cells of the frame whose number is `i` modulo `g`. -/
def FC (m g i : ℤ) : Set (ℤ × ℤ) := {c | ∃ p, g ∣ p - i ∧ c = fpos m p}

/-- The frame edges `p, p + k` with `p = i` modulo `g`. -/
def FE (m k g i : ℤ) : Set (Sym2 (ℤ × ℤ)) :=
  {e | ∃ p, g ∣ p - i ∧ e = s(fpos m p, fpos m (p + k))}

/-- **Lemma 5.** With `g = gcd (k, 4 * m)`, each class modulo `g` of frame cells is one cycle, with
all the edges `p, p + k`. -/
lemma frame_HC {m k : ℤ} (hk : 1 ≤ k) (hkm : k ≤ m) (i : ℤ) :
    HC (Mv k) (FC m (Int.gcd k (4 * m)) i) (FE m k (Int.gcd k (4 * m)) i) := by
  have hg0 : 0 < Int.gcd k (4 * m) := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨k', hk'⟩ := Int.gcd_dvd_left k (4 * m)
  obtain ⟨L, hL⟩ := Int.gcd_dvd_right k (4 * m)
  have hbez := Int.gcd_eq_gcd_ab k (4 * m)
  generalize Int.gcdA k (4 * m) = a at hbez
  generalize Int.gcdB k (4 * m) = b at hbez
  generalize hgg : ((Int.gcd k (4 * m) : ℕ) : ℤ) = g at *
  have hg : 0 < g := by omega
  have h1 : 1 = k' * a + L * b := by
    have : g * 1 = g * (k' * a + L * b) := by
      calc g * 1 = k * a + 4 * m * b := by rw [mul_one]; exact hbez
        _ = g * k' * a + g * L * b := by rw [← hk', ← hL]
        _ = _ := by ring
    exact mul_left_cancel₀ hg.ne' this
  have hLpos : 0 < L := by
    by_contra h
    have : g * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le (by omega)
    omega
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ, L = L' + 1 := ⟨(L - 1).toNat, by omega⟩
  let f : ℕ → ℤ × ℤ := fun t => fpos m (i + t * k)
  have hfL : f (L' + 1) = f 0 := by
    have : i + ((L' + 1 : ℕ) : ℤ) * k = i + ((0 : ℕ) : ℤ) * k + 4 * m * k' := by
      push_cast; rw [← hL', hL, hk']
      ring
    simp only [f]; rw [this, fpos_add_mul]
  have hinj : Set.InjOn f (Set.Iic L') := by
    intro t ht s hs hts
    simp only [Set.mem_Iic] at ht hs
    obtain ⟨q, hq⟩ := fpos_inj (by omega) hts
    have h2 : ((t : ℤ) - s) * k' = L * q := by
      have : g * (((t : ℤ) - s) * k') = g * (L * q) := by
        calc g * (((t : ℤ) - s) * k') = (t - s) * (g * k') := by ring
          _ = (i + t * k) - (i + s * k) := by rw [← hk']; ring
          _ = _ := by rw [hq, hL]; ring
      exact mul_left_cancel₀ hg.ne' this
    have h3 : (t : ℤ) - s = L * (q * a + (t - s) * b) := by
      calc (t : ℤ) - s = (t - s) * (k' * a + L * b) := by rw [← h1, mul_one]
        _ = ((t - s) * k') * a + L * ((t - s) * b) := by ring
        _ = _ := by rw [h2]; ring
    have h4 : (t : ℤ) - s = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd ⟨_, h3⟩
      rw [abs_lt]; omega
    omega
  -- every number in the class is met
  have hmeet : ∀ p, g ∣ p - i → ∃ t ≤ L', ∃ q, p = i + (t : ℕ) * k + 4 * m * q := by
    rintro p ⟨s, hs⟩
    have e1 := Int.emod_nonneg (s * a) hLpos.ne'
    have e2 := Int.emod_lt_of_pos (s * a) hLpos
    have e3 := Int.emod_add_mul_ediv (s * a) L
    refine ⟨(s * a % L).toNat, by omega, s * b + (s * a / L) * k', ?_⟩
    rw [Int.toNat_of_nonneg e1]
    have e4 : s * a % L = s * a - L * (s * a / L) := by omega
    rw [e4]
    calc p = i + s * g := by linarith [mul_comm g s]
      _ = i + s * (k * a + 4 * m * b) := by rw [← hbez]
      _ = i + (s * a) * k + 4 * m * (s * b) := by ring
      _ = i + (s * a - L * (s * a / L)) * k + 4 * m * (s * b)
            + L * (s * a / L) * k := by ring
      _ = i + (s * a - L * (s * a / L)) * k + 4 * m * (s * b)
            + (g * L) * ((s * a / L) * k') := by
          have : L * (s * a / L) * k = (g * L) * ((s * a / L) * k') := by
            rw [hk']; ring
          rw [this]
      _ = _ := by rw [← hL]; ring
  have hstep : ∀ t, Mv k (f t) (f (t + 1)) := by
    intro t
    have := fpos_step hk hkm (i + t * k)
    have e : i + (t : ℤ) * k + k = i + ((t + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rw [e] at this; exact this
  have hP := HP.ofFun f L' hinj (fun t _ => hstep t)
  refine ⟨f 0, f L', _, hP.mono (S' := FC m g i) ?_ le_rfl, ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨i + t * k, ⟨t * k', by rw [hk']; ring⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, ht, q, rfl⟩ := hmeet p hp
      exact ⟨t, ht, (fpos_add_mul _ _ _).symm⟩
  · rw [← hfL]; exact hstep L'
  · rintro e ⟨p, hp, rfl⟩
    obtain ⟨t, ht, q, rfl⟩ := hmeet p hp
    have e2 : i + (t : ℤ) * k + 4 * m * q + k = i + ((t + 1 : ℕ) : ℤ) * k + 4 * m * q := by
      push_cast; ring
    rw [e2, fpos_add_mul, fpos_add_mul]
    rcases Nat.lt_or_ge t L' with h | h
    · exact Or.inr ⟨t, h, rfl⟩
    · obtain rfl : t = L' := by omega
      left
      change s(f t, f (t + 1)) = _
      rw [hfL, Sym2.eq_swap]

/-- The frame cells are exactly the cells with a number. -/
lemma mem_frame {m : ℤ} (hm : 1 ≤ m) (c : ℤ × ℤ) :
    (∃ p, c = fpos m p) ↔
      c ∈ Board m ∧ (c.1 = 0 ∨ c.1 = m ∨ c.2 = 0 ∨ c.2 = m) := by
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := Int.emod_nonneg p (show 4 * m ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos p (show 0 < 4 * m by omega)
    unfold fpos Board
    generalize p % (4 * m) = r at *
    split_ifs <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | (simp only; omega) | simp
  · obtain ⟨x, y⟩ := c
    rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only at h1 h2 h3 h4 h5
    by_cases hy : y = 0 ∧ x < m
    · refine ⟨x, ?_⟩
      rw [fpos_of_lt (by omega) (by omega)]
      split_ifs <;> apply Prod.ext <;> simp only <;> omega
    by_cases hx : x = m ∧ y < m
    · refine ⟨m + y, ?_⟩
      rw [fpos_of_lt (by omega) (by omega)]
      split_ifs <;> apply Prod.ext <;> simp only <;> omega
    by_cases hy' : y = m ∧ 0 < x
    · refine ⟨3 * m - x, ?_⟩
      rw [fpos_of_lt (by omega) (by omega)]
      split_ifs <;> apply Prod.ext <;> simp only <;> omega
    · refine ⟨4 * m - y, ?_⟩
      rw [fpos_of_lt (by omega) (by omega)]
      split_ifs <;> apply Prod.ext <;> simp only <;> omega

/-! ## Adding a frame (Part B) -/

lemma sym2_congr {V : Type*} {a b a' b' : V} (h : a = a') (h' : b = b') : s(a, b) = s(a', b') := by
  rw [h, h']

/-- The half turn that puts the board `{0, ..., m - 2}^2` on `{1, ..., m - 1}^2`. -/
def turn (m : ℤ) (c : ℤ × ℤ) : ℤ × ℤ := (m - 1 - c.1, m - 1 - c.2)

/-- The shift that puts the board `{0, ..., m - 2}^2` on `{1, ..., m - 1}^2`. -/
def shift (c : ℤ × ℤ) : ℤ × ℤ := (c.1 + 1, c.2 + 1)

/-- The inner board `{1, ..., m - 1}^2`. -/
def Inner (m : ℤ) : Set (ℤ × ℤ) := {c | 1 ≤ c.1 ∧ c.1 ≤ m - 1 ∧ 1 ≤ c.2 ∧ c.2 ≤ m - 1}

/-- The invariant: the board `{0, ..., m}^2` has a closed tour which contains the `k` edges
`(m - i, m), (m, m - k + i)`, `1 ≤ i ≤ k`, at the upper right corner. (For `i < k` these are
the corner edges, for `i = k` it is the edge `(m - k, m), (m, m)` of the upper side.) -/
def Inv (k m : ℤ) : Prop :=
  HC (Mv k) (Board m) {e | ∃ i, 1 ≤ i ∧ i ≤ k ∧ e = s((m - i, m), (m, m - k + i))}

lemma turn_HC {k m : ℤ} {F : Set (Sym2 (ℤ × ℤ))} (h : HC (Mv k) (Board (m - 2)) F) :
    HC (Mv k) (Inner m) (Sym2.map (turn m) '' F) := by
  refine (h.map (turn m) ?_ ?_).mono ?_ le_rfl
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
    simp only [turn, Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
    unfold Mv turn at *
    simp only at h ⊢
    rw [← h, abs_sub_comm x, abs_sub_comm y]
    congr 2 <;> ring
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3, h4⟩, h⟩
      simp only [turn, Prod.mk.injEq] at *
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · rintro ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      refine ⟨(m - 1 - x, m - 1 - y), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · simp [turn]

lemma shift_HC {k m : ℤ} {F : Set (Sym2 (ℤ × ℤ))} (h : HC (Mv k) (Board (m - 2)) F) :
    HC (Mv k) (Inner m) (Sym2.map shift '' F) := by
  refine (h.map shift ?_ ?_).mono ?_ le_rfl
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
    simp only [shift, Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
    unfold Mv shift at *
    simp only at h ⊢
    rw [← h]
    congr 2 <;> ring
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3, h4⟩, h⟩
      simp only [shift, Prod.mk.injEq] at *
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · rintro ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      refine ⟨(x - 1, y - 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · simp [shift]

lemma inner_not_frame {m p : ℤ} (hm : 1 ≤ m) : fpos m p ∉ Inner m := by
  rintro ⟨h1, h2, h3, h4⟩
  have := ((mem_frame hm _).1 ⟨p, rfl⟩).2
  omega

/-- The board is the inner board and the frame. -/
lemma board_eq {m : ℤ} (hm : 1 ≤ m) :
    Board m = Inner m ∪ {c | ∃ p, c = fpos m p} := by
  ext c
  rw [Set.mem_union, Set.mem_ofPred_eq, mem_frame hm]
  constructor
  · rintro h
    have := h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases h5 : c.1 = 0 ∨ c.1 = m ∨ c.2 = 0 ∨ c.2 = m
    · exact Or.inr ⟨this, h5⟩
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro (⟨h1, h2, h3, h4⟩ | h)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · exact h.1

/-- The upper right corner edges as frame edges. -/
lemma corner_edge {k m i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ k) (h3 : k ≤ m) :
    s((m - i, m), (m, m - k + i)) = s(fpos m (2 * m - k + i), fpos m (2 * m - k + i + k)) := by
  rw [Sym2.eq_swap]
  rw [fpos_of_lt (by omega) (by omega), fpos_of_lt (by omega) (by omega)]
  apply sym2_congr <;> split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- **Step.** From the board of side `m - 1` to the board of side `m + 1`. -/
lemma Inv.step {k m : ℤ} (hk : 1 ≤ k) (hko : Odd k) (hkm : k + 2 ≤ m)
    (h : Inv k (m - 2)) : Inv k m := by
  have hin := turn_HC h
  have hfr := fun i => frame_HC hk (show k ≤ m by omega) i
  have hgpos : 0 < Int.gcd k (4 * m) := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hgk : ((Int.gcd k (4 * m) : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left k (4 * m)
  have hgm : ((Int.gcd k (4 * m) : ℕ) : ℤ) ∣ 4 * m := Int.gcd_dvd_right k (4 * m)
  generalize Int.gcd k (4 * m) = g at *
  have hgle : (g : ℤ) ≤ k := Int.le_of_dvd (by omega) hgk
  -- if `g = k` then `k` divides `m`, and `2 * k ≤ m`
  have h2k : (g : ℤ) = k → 2 * k ≤ m := by
    intro hg
    rw [hg] at hgm
    have hc : IsCoprime k 4 := by
      obtain ⟨r, hr⟩ := hko
      have h2 : IsCoprime k 2 := ⟨1, -r, by rw [hr]; ring⟩
      have := h2.mul_right h2
      norm_num at this; exact this
    obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left hgm
    have : 1 < q := by
      by_contra hq1
      have : k * q ≤ k * 1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : k * 2 ≤ k * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  -- the edges of the new frame cycles, and the edges of the inner tour, which are switched
  let u : ℕ → ℤ × ℤ := fun i => ((i : ℤ), 0)
  let v : ℕ → ℤ × ℤ := fun i => if (i : ℤ) < k then (0, k - i) else (2 * k, 0)
  let u' : ℕ → ℤ × ℤ := fun i => if (i : ℤ) < k then (1, k - i + 1) else (1, 1)
  let v' : ℕ → ℤ × ℤ := fun i => ((i : ℤ) + 1, 1)
  have key := HC.merge (Mv.symm) hin g (fun i => FC m g i) (fun i => FE m k g i) u v u' v'
    (fun i _ _ => hfr i)
    (by
      rintro i _ _ x hx ⟨p, _, rfl⟩
      exact inner_not_frame (by omega) hx)
    (by
      rintro i j h1 h2 h3 x ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
      have e1 := hgm.trans (fpos_inj (by omega) hpq)
      have e2 : (g : ℤ) ∣ (j : ℤ) - i := by
        have := (hp.sub hq).sub e1
        have e : p - i - (q - j) - (p - q) = (j : ℤ) - i := by ring
        rwa [e] at this
      have := Int.le_of_dvd (by omega) e2
      omega)
    (by
      intro i h1 h2
      by_cases hi : (i : ℤ) < k
      · refine ⟨i - k, by simpa using hgk, ?_⟩
        have e1 : (i : ℤ) - k + 4 * m = i - k + 4 * m * 1 := by ring
        rw [← fpos_add_mul m (i - k) 1, ← e1, sub_add_cancel, fpos_of_lt (by omega) (by omega),
          fpos_of_lt (by omega) (by omega), Sym2.eq_swap]
        simp only [u, v, if_pos hi]
        refine sym2_congr ?_ ?_ <;> (try split_ifs) <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
      · have := h2k (by omega)
        refine ⟨i, by simp, ?_⟩
        rw [fpos_of_lt (by omega) (by omega), fpos_of_lt (by omega) (by omega)]
        simp only [u, v, if_neg hi]
        refine sym2_congr ?_ ?_ <;> (try split_ifs) <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)
    (by
      intro i h1 h2
      refine ⟨_, ⟨i, by omega, by omega, rfl⟩, ?_⟩
      simp only [Sym2.map_mk, turn, u', v']
      rw [Sym2.eq_swap]
      refine sym2_congr ?_ ?_ <;> (try split_ifs) <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)
    (by
      intro i j h1 h2 h3 he
      simp only [u', v'] at he
      rw [if_pos (by omega)] at he
      rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩ <;> split_ifs at a b <;>
      simp only [Prod.mk.injEq] at a b <;> omega)
    (by
      intro i h1 h2
      simp only [Mv, u, u']
      split_ifs <;> simp only [abs_eq_max_neg] <;> omega)
    (by
      intro i h1 h2
      simp only [Mv, v, v']
      split_ifs <;> simp only [abs_eq_max_neg] <;> omega)
  refine key.mono ?_ ?_
  · rw [board_eq (by omega)]
    congr 1
    ext c
    constructor
    · rintro ⟨i, _, _, p, _, hp⟩; exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩
      have e1 := Int.emod_nonneg (p - 1) (show (g : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_lt_of_pos (p - 1) (show (0 : ℤ) < g by omega)
      refine ⟨((p - 1) % g).toNat + 1, by omega, by omega, p, ?_, hp⟩
      push_cast
      rw [Int.toNat_of_nonneg e1]
      have := Int.dvd_self_sub_emod (x := p - 1) (m := (g : ℤ))
      have e : p - ((p - 1) % g + 1) = p - 1 - (p - 1) % g := by ring
      rw [e]; exact this
  · rintro e ⟨i, h1, h2, rfl⟩
    right
    have hce := corner_edge h1 h2 (show k ≤ m by omega)
    generalize hp : 2 * m - k + i = p at hce
    have e1 := Int.emod_nonneg (p - 1) (show (g : ℤ) ≠ 0 by omega)
    have e2 := Int.emod_lt_of_pos (p - 1) (show (0 : ℤ) < g by omega)
    refine ⟨((p - 1) % g).toNat + 1, by omega, by omega, ⟨p, ?_, hce⟩, ?_⟩
    · push_cast
      rw [Int.toNat_of_nonneg e1]
      have := Int.dvd_self_sub_emod (x := p - 1) (m := (g : ℤ))
      have e : p - ((p - 1) % g + 1) = p - 1 - (p - 1) % g := by ring
      rw [e]; exact this
    · intro he
      simp only [u, v] at he
      rcases Sym2.eq_iff.1 he with ⟨a, _⟩ | ⟨a, b⟩
      · simp only [Prod.mk.injEq] at a; omega
      · split_ifs at a <;> simp only [Prod.mk.injEq] at a b <;> omega

/-- The case `k = 1`, side 2: the frame is the whole board. -/
lemma Inv.one : Inv 1 1 := by
  have h := frame_HC (m := 1) (k := 1) le_rfl le_rfl 0
  have hg : ((Int.gcd 1 (4 * 1) : ℕ) : ℤ) = 1 := by norm_num
  rw [hg] at h
  refine h.mono ?_ ?_
  · rw [board_eq le_rfl]
    ext c
    constructor
    · rintro ⟨p, _, hp⟩; exact Or.inr ⟨p, hp⟩
    · rintro (⟨h1, h2, _⟩ | ⟨p, hp⟩)
      · omega
      · exact ⟨p, one_dvd _, hp⟩
  · rintro e ⟨i, h1, h2, rfl⟩
    exact ⟨2 * 1 - 1 + i, one_dvd _, corner_edge h1 h2 le_rfl⟩

/-! ## The tightest board: side `2n = k + 1` (Part A)

All cells are written with `k = 2 * n - 1`. The quarter turn is `(x, y) ↦ (k - y, x)`. -/

/-- The cells of the levels `≤ c` in position 0: `x + y ≤ c` at the lower left corner, and
`(x - n) + (y - n) ≤ c - 1` in the upper right quadrant. -/
def TT (n c x y : ℤ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ c) ∨ (n ≤ x ∧ n ≤ y ∧ x + y ≤ 2 * n + c - 1)

/-- The cells of level `c` in position 0. -/
def QQ (n c x y : ℤ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y ∧ x + y = c) ∨ (n ≤ x ∧ n ≤ y ∧ x + y = 2 * n + c - 1)

/-- The cells of level `c` in position 0, without the cell `(c, 0)`. -/
def QQ' (n c x y : ℤ) : Prop := QQ n c x y ∧ ¬ (x = c ∧ y = 0)

/-- The path `a_0, b_0, a_1, b_1, ...` of level `c`. -/
def lev (n c : ℤ) (t : ℕ) : ℤ × ℤ :=
  if t % 2 = 0 then (((t / 2 : ℕ) : ℤ), c - (t / 2 : ℕ))
  else (n + (t / 2 : ℕ), n + c - 1 - (t / 2 : ℕ))

lemma lev_inj {n c : ℤ} (L : ℕ) :
    Set.InjOn (lev n c) (Set.Iic L) := by
  intro t ht s hs h
  simp only [Set.mem_Iic] at ht hs
  unfold lev at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma lev_step {n c : ℤ} (hn : 1 ≤ n) (t : ℕ) :
    Mv (2 * n - 1) (lev n c t) (lev n c (t + 1)) := by
  unfold lev Mv
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

/-- The path `P(c)` from `(0, c)` to `(c, 0)`. -/
lemma lev_full {n : ℤ} {c : ℕ} (hc : (c : ℤ) ≤ n - 1) :
    HP (Mv (2 * n - 1)) {p | QQ n c p.1 p.2} ∅ (0, (c : ℤ)) ((c : ℤ), 0) := by
  have h := HP.ofFun (R := Mv (2 * n - 1)) (lev n c) (2 * c) (lev_inj _)
    (fun t _ => lev_step (by omega) t)
  have e0 : lev n c 0 = (0, (c : ℤ)) := by simp [lev]
  have e1 : lev n c (2 * c) = ((c : ℤ), 0) := by simp [lev]
  rw [e0, e1] at h
  refine h.mono ?_ (Set.empty_subset _)
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, QQ]
  constructor
  · rintro ⟨t, ht, h⟩
    unfold lev at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨2 * x.toNat, by omega, ?_⟩
      unfold lev; rw [if_pos (by omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · refine ⟨2 * (x - n).toNat + 1, by omega, ?_⟩
      unfold lev; rw [if_neg (by omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The path `P'(c)` from `(0, c)` to `(n + c - 1, n)`. -/
lemma lev_part {n : ℤ} {c : ℕ} (hc0 : 1 ≤ c) (hc : (c : ℤ) ≤ n - 1) :
    HP (Mv (2 * n - 1)) {p | QQ' n c p.1 p.2} ∅ (0, (c : ℤ)) (n + c - 1, n) := by
  have h := HP.ofFun (R := Mv (2 * n - 1)) (lev n c) (2 * c - 1) (lev_inj _)
    (fun t _ => lev_step (by omega) t)
  have e0 : lev n c 0 = (0, (c : ℤ)) := by simp [lev]
  have e1 : lev n c (2 * c - 1) = (n + c - 1, n) := by
    unfold lev; rw [if_neg (by omega)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  rw [e0, e1] at h
  refine h.mono ?_ (Set.empty_subset _)
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, QQ, QQ']
  constructor
  · rintro ⟨t, ht, h⟩
    unfold lev at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, h4⟩
    · refine ⟨2 * x.toNat, by omega, ?_⟩
      unfold lev; rw [if_pos (by omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · refine ⟨2 * (x - n).toNat + 1, by omega, ?_⟩
      unfold lev; rw [if_neg (by omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The three turns of a path. -/
lemma HP.turn1 {k K : ℤ} {A : ℤ → ℤ → Prop} {F : Set (Sym2 (ℤ × ℤ))} {u v : ℤ × ℤ}
    (h : HP (Mv k) {p | A p.1 p.2} F u v) :
    HP (Mv k) {p | A p.2 (K - p.1)} ∅ (K - u.2, u.1) (K - v.2, v.1) := by
  refine (h.map (R' := Mv k) (fun p => (K - p.2, p.1)) ?_ ?_).mono ?_ (Set.empty_subset _)
  · rintro ⟨x, y⟩ _ ⟨z, w⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨x, y⟩ _ ⟨z, w⟩ _ h
    unfold Mv at *
    simp only [abs_eq_max_neg] at h ⊢
    omega
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨z, w⟩, hz, h⟩
      simp only [Prod.mk.injEq, Set.mem_ofPred_eq] at *
      obtain ⟨rfl, rfl⟩ := h
      simpa using hz
    · intro h; exact ⟨(y, K - x), h, by simp⟩

lemma HP.turn2 {k K : ℤ} {A : ℤ → ℤ → Prop} {F : Set (Sym2 (ℤ × ℤ))} {u v : ℤ × ℤ}
    (h : HP (Mv k) {p | A p.1 p.2} F u v) :
    HP (Mv k) {p | A (K - p.1) (K - p.2)} ∅ (K - u.1, K - u.2) (K - v.1, K - v.2) :=
  HP.turn1 (A := fun x y => A y (K - x)) (h.turn1 (K := K))

lemma HP.turn3 {k K : ℤ} {A : ℤ → ℤ → Prop} {F : Set (Sym2 (ℤ × ℤ))} {u v : ℤ × ℤ}
    (h : HP (Mv k) {p | A p.1 p.2} F u v) :
    HP (Mv k) {p | A (K - p.2) p.1} ∅ (u.2, K - u.1) (v.2, K - v.1) := by
  have := HP.turn1 (A := fun x y => A (K - x) (K - y)) (K := K) (h.turn2 (K := K))
  simpa using this

/-- The set of the first part of level `c`. -/
def S1 (n c : ℤ) : Set (ℤ × ℤ) :=
  {p | QQ n c p.1 p.2 ∨ p = (2 * n - 1, c) ∨ p = (2 * n - 1 - c, 2 * n - 1) ∨
    QQ n c (2 * n - 1 - p.2) p.1 ∨ QQ' n c (2 * n - 1 - p.1) (2 * n - 1 - p.2)}

/-- The set of the second part of level `c`. -/
def S2 (n c : ℤ) : Set (ℤ × ℤ) := {p | QQ' n c p.2 (2 * n - 1 - p.1)}

lemma S1_path {n : ℤ} {c : ℕ} (hc0 : 1 ≤ c) (hc : (c : ℤ) ≤ n - 1) :
    HP (Mv (2 * n - 1)) (S1 n c) ∅ (0, (c : ℤ)) (n - c, n - 1) := by
  have p0 := lev_full hc
  have p3 := ((lev_full hc).turn3 (K := 2 * n - 1)).reverse Mv.symm
  have p2 := (lev_part hc0 hc).turn2 (K := 2 * n - 1)
  have s1 := HP.single (R := Mv (2 * n - 1)) ((2 * n - 1, (c : ℤ)) : ℤ × ℤ)
  have s2 := HP.single (R := Mv (2 * n - 1)) ((2 * n - 1 - (c : ℤ), 2 * n - 1) : ℤ × ℤ)
  have q1 := p3.append p2 (by simp only [Mv, abs_eq_max_neg]; omega) (by
    rintro ⟨x, y⟩ h1 h2
    simp only [QQ, QQ', Set.mem_ofPred_eq] at h1 h2; omega)
  have q2 := s2.append q1 (by simp only [Mv, abs_eq_max_neg]; omega) (by
    rintro ⟨x, y⟩ h1 h2
    simp only [QQ, QQ', Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1 h2; omega)
  have q3 := s1.append q2 (by simp only [Mv, abs_eq_max_neg]; omega) (by
    rintro ⟨x, y⟩ h1 h2
    simp only [QQ, QQ', Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1 h2; omega)
  have q4 := p0.append q3 (by simp only [Mv, abs_eq_max_neg]; omega) (by
    rintro ⟨x, y⟩ h1 h2
    simp only [QQ, QQ', Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1 h2; omega)
  have e : ((2 * n - 1 - (n + (c : ℤ) - 1, n).1, 2 * n - 1 - (n + (c : ℤ) - 1, n).2) : ℤ × ℤ)
      = (n - c, n - 1) := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  rw [e] at q4
  refine q4.mono ?_ (Set.empty_subset _)
  ext p
  simp only [S1, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]

lemma S2_path {n : ℤ} {c : ℕ} (hc0 : 1 ≤ c) (hc : (c : ℤ) ≤ n - 1) :
    HP (Mv (2 * n - 1)) (S2 n c) ∅ (n - 1, n + c - 1) (2 * n - 1 - c, 0) := by
  have p1 := ((lev_part hc0 hc).turn1 (K := 2 * n - 1)).reverse Mv.symm
  have e : ((2 * n - 1 - (n + (c : ℤ) - 1, n).2, (n + (c : ℤ) - 1, n).1) : ℤ × ℤ)
      = (n - 1, n + c - 1) := by
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  rw [e] at p1
  exact p1

/-- All cells of the levels `≤ c`. -/
def Lv (n c : ℤ) : Set (ℤ × ℤ) :=
  {p | TT n c p.1 p.2 ∨ TT n c p.2 (2 * n - 1 - p.1) ∨
    TT n c (2 * n - 1 - p.1) (2 * n - 1 - p.2) ∨ TT n c (2 * n - 1 - p.2) p.1}

lemma TT_succ {n c x y : ℤ} (hc : 1 ≤ c) :
    TT n c x y ↔ TT n (c - 1) x y ∨ QQ n c x y := by
  unfold TT QQ; omega

lemma QQ_iff {n c x y : ℤ} (hc : 0 ≤ c) :
    QQ n c x y ↔ QQ' n c x y ∨ (x = c ∧ y = 0) := by
  unfold QQ' QQ; omega

lemma Lv_succ {n c : ℤ} (hc : 1 ≤ c) : Lv n c = S1 n c ∪ (Lv n (c - 1) ∪ S2 n c) := by
  ext ⟨x, y⟩
  have e1 : ((x, y) : ℤ × ℤ) = (2 * n - 1, c) ↔ (y = c ∧ 2 * n - 1 - x = 0) := by
    rw [Prod.mk.injEq]; omega
  have e2 : ((x, y) : ℤ × ℤ) = (2 * n - 1 - c, 2 * n - 1) ↔
      (2 * n - 1 - x = c ∧ 2 * n - 1 - y = 0) := by
    rw [Prod.mk.injEq]; omega
  simp only [Lv, S1, S2, Set.mem_union, Set.mem_ofPred_eq, e1, e2]
  rw [TT_succ hc, TT_succ (x := y) hc, TT_succ (x := 2 * n - 1 - x) hc,
    TT_succ (x := 2 * n - 1 - y) hc, QQ_iff (x := y) (y := 2 * n - 1 - x) (by omega),
    QQ_iff (x := 2 * n - 1 - x) (by omega)]
  simp only [or_assoc, or_comm, or_left_comm]

lemma S1_S2 {n c : ℤ} (hc0 : 1 ≤ c) (hc : c ≤ n - 1) : ∀ p ∈ S1 n c, p ∉ S2 n c := by
  rintro ⟨x, y⟩ h1 h2
  simp only [S1, S2, QQ', QQ, Set.mem_ofPred_eq, Prod.mk.injEq] at h1 h2
  rcases h1 with h | h | h | h | h <;> omega

lemma S1_Lv {n c : ℤ} (hc0 : 1 ≤ c) (hc : c ≤ n - 1) : ∀ p ∈ S1 n c, p ∉ Lv n (c - 1) := by
  rintro ⟨x, y⟩ h1 h2
  simp only [S1, Lv, QQ', QQ, TT, Set.mem_ofPred_eq, Prod.mk.injEq] at h1 h2
  rcases h1 with h | h | h | h | h <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

lemma S2_Lv {n c : ℤ} (hc0 : 1 ≤ c) (hc : c ≤ n - 1) : ∀ p ∈ S2 n c, p ∉ Lv n (c - 1) := by
  rintro ⟨x, y⟩ h1 h2
  simp only [S2, Lv, QQ', QQ, TT, Set.mem_ofPred_eq] at h1 h2
  rcases h2 with h2 | h2 | h2 | h2 <;> omega

/-- **Proposition 3.** The levels `0, ..., c` have a Hamiltonian path from `(0, c)` to
`(k - c, 0)`, for `c ≤ n - 2`. -/
lemma level_path {n : ℤ} (hn : 2 ≤ n) (c : ℕ) (hc : (c : ℤ) ≤ n - 2) :
    HP (Mv (2 * n - 1)) (Lv n c) ∅ (0, (c : ℤ)) (2 * n - 1 - c, 0) := by
  induction c with
  | zero =>
    have s0 := HP.single (R := Mv (2 * n - 1)) ((0, 0) : ℤ × ℤ)
    have s1 := HP.single (R := Mv (2 * n - 1)) ((2 * n - 1, 0) : ℤ × ℤ)
    have s2 := HP.single (R := Mv (2 * n - 1)) ((2 * n - 1, 2 * n - 1) : ℤ × ℤ)
    have s3 := HP.single (R := Mv (2 * n - 1)) ((0, 2 * n - 1) : ℤ × ℤ)
    have q1 := s2.append s1 (by simp only [Mv, abs_eq_max_neg]; omega) (by
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2; omega)
    have q2 := s3.append q1 (by simp only [Mv, abs_eq_max_neg]; omega) (by
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2; omega)
    have q3 := s0.append q2 (by simp only [Mv, abs_eq_max_neg]; omega) (by
      rintro ⟨x, y⟩ h1 h2
      simp only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2; omega)
    have e : ((2 * n - 1 - ((0 : ℕ) : ℤ), 0) : ℤ × ℤ) = (2 * n - 1, 0) := by simp
    rw [e]
    refine q3.mono ?_ (Set.empty_subset _)
    ext ⟨x, y⟩
    simp only [Lv, TT, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h | h) <;> omega
    · rintro (h | h | h | h) <;> omega
  | succ c ih =>
    have h0 := (ih (by omega)).reverse Mv.symm
    have h1 := S1_path (n := n) (c := c + 1) (by omega) (by omega)
    have h2 := S2_path (n := n) (c := c + 1) (by omega) (by omega)
    have ec : (c : ℤ) = ((c + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have c1 : (1 : ℤ) ≤ ((c + 1 : ℕ) : ℤ) := by omega
    have c2 : ((c + 1 : ℕ) : ℤ) ≤ n - 1 := by omega
    rw [ec] at h0
    generalize ((c + 1 : ℕ) : ℤ) = d at *
    have q1 := h0.append h2 (by simp only [Mv, abs_eq_max_neg]; omega)
      (fun p hp hp' => S2_Lv c1 c2 p hp' hp)
    have q2 := h1.append q1 (by simp only [Mv, abs_eq_max_neg]; omega) (by
      rintro p hp (hp' | hp')
      · exact S1_Lv c1 c2 p hp hp'
      · exact S1_S2 c1 c2 p hp hp')
    exact q2.mono (Lv_succ c1).symm (Set.empty_subset _)

/-- The levels `0, ..., n - 1` fill the board (Lemma 1). -/
lemma Lv_board {n : ℤ} (hn : 1 ≤ n) : Lv n (n - 1) = Board (2 * n - 1) := by
  ext ⟨x, y⟩
  simp only [Lv, TT, Board, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h | h | h) <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_ge x n with hx | hx <;> rcases lt_or_ge y n with hy | hy <;> omega

/-- **Proposition 4.** The board of side `k + 1 = 2n`, `n ≥ 2`, has a closed tour which contains
the edge `(0, n - 1), (n, 0)`. -/
lemma tight_board {n : ℤ} (hn : 2 ≤ n) :
    HC (Mv (2 * n - 1)) (Board (2 * n - 1)) {s((0, n - 1), (n, 0))} := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, n - 1 = c + 1 := ⟨(n - 2).toNat, by omega⟩
  have h0 := (level_path hn c (by omega)).reverse Mv.symm
  have h1 := S1_path (n := n) (c := c + 1) (by omega) (by omega)
  have h2 := S2_path (n := n) (c := c + 1) (by omega) (by omega)
  have ec : (c : ℤ) = (n - 1) - 1 := by omega
  have ec' : ((c + 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [ec] at h0
  rw [ec'] at h1 h2
  have c1 : 1 ≤ n - 1 := by omega
  have q1 := h1.append h0 (by simp only [Mv, abs_eq_max_neg]; omega) (S1_Lv c1 le_rfl)
  have q2 := h2.append q1 (by simp only [Mv, abs_eq_max_neg]; omega) (by
    rintro p hp (hp' | hp')
    · exact S1_S2 c1 le_rfl p hp' hp
    · exact S2_Lv c1 le_rfl p hp hp')
  refine HC.mono ⟨_, _, _, q2, by simp only [Mv, abs_eq_max_neg]; omega, Set.Subset.rfl⟩ ?_ ?_
  · rw [← Lv_board (by omega), Lv_succ c1]
    ext p; simp only [Set.mem_union]; tauto
  · rintro e he
    rw [Set.mem_singleton_iff] at he
    right; left
    rw [he, Sym2.eq_swap]
    refine sym2_congr ?_ rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-! ## The induction and the theorem -/

/-- **First frame.** From the tightest board, side `k + 1`, to side `k + 3`; `k = 2 * n - 1 ≥ 3`.
The new frame is a single cycle, as `gcd (k, 4 * (k + 2)) = 1`. -/
lemma Inv.first {n : ℤ} (hn : 2 ≤ n) : Inv (2 * n - 1) (2 * n + 1) := by
  have hT := tight_board hn
  have e0 : 2 * n - 1 = 2 * n + 1 - 2 := by ring
  rw [e0, ← e0] at hT
  have hin : HC (Mv (2 * n - 1)) (Inner (2 * n + 1)) (Sym2.map shift '' {s((0, n - 1), (n, 0))}) := by
    apply shift_HC
    rw [show 2 * n + 1 - 2 = 2 * n - 1 by ring]; exact hT
  have hfr := frame_HC (m := 2 * n + 1) (k := 2 * n - 1) (by omega) (by omega) 0
  have hg : ((Int.gcd (2 * n - 1) (4 * (2 * n + 1)) : ℕ) : ℤ) = 1 := by
    have h2 : IsCoprime (2 * n - 1) 2 := ⟨-1, n, by ring⟩
    have h8 : IsCoprime (2 * n - 1) (2 * 2 * 2) := (h2.mul_right h2).mul_right h2
    have : IsCoprime (2 * n - 1) (4 * (2 * n + 1)) := by
      have := h8.add_mul_left_right 4
      have e : (2 * 2 * 2 + (2 * n - 1) * 4 : ℤ) = 4 * (2 * n + 1) := by ring
      rwa [e] at this
    exact_mod_cast Int.isCoprime_iff_gcd_eq_one.1 this
  rw [hg] at hfr
  have key := HC.switch Mv.symm hfr hin (u := (0, n - 1)) (v := (n, 0))
    (u' := (n + 1, 1)) (v' := (1, n)) (by
      rintro x ⟨p, _, rfl⟩ hx
      exact inner_not_frame (by omega) hx)
    (by
      refine ⟨4 * (2 * n + 1) - (n - 1), one_dvd _, ?_⟩
      have e : 4 * (2 * n + 1) - (n - 1) + (2 * n - 1) = n + 4 * (2 * n + 1) * 1 := by ring
      rw [e, fpos_add_mul, fpos_of_lt (by omega) (by omega), fpos_of_lt (by omega) (by omega)]
      apply sym2_congr <;> split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)
    (by
      refine ⟨_, rfl, ?_⟩
      simp only [Sym2.map_mk, shift]
      rw [Sym2.eq_swap]
      apply sym2_congr <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)
    (by simp only [Mv, abs_eq_max_neg]; omega) (by simp only [Mv, abs_eq_max_neg]; omega)
  refine key.mono ?_ ?_
  · rw [board_eq (by omega), Set.union_comm]
    congr 1
    ext c
    constructor
    · rintro ⟨p, _, hp⟩; exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩; exact ⟨p, one_dvd _, hp⟩
  · rintro e ⟨i, h1, h2, rfl⟩
    left
    refine ⟨⟨_, one_dvd _, corner_edge h1 h2 (by omega)⟩, ?_⟩
    intro he
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [Prod.mk.injEq] at a b <;> omega

/-- The step, repeated `j` times. -/
lemma Inv.steps {k m : ℤ} (hk : 1 ≤ k) (hko : Odd k) (hkm : k ≤ m) (h : Inv k m) (j : ℕ) :
    Inv k (m + 2 * j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply Inv.step hk hko (by push_cast; omega)
    have : m + 2 * ((j + 1 : ℕ) : ℤ) - 2 = m + 2 * j := by push_cast; ring
    rw [this]; exact ih

/-- The if direction, in `ℤ x ℤ`: a tour of the board of side `2 * n` for each odd
`k ≤ 2 * n - 1`. -/
lemma exists_board_tour {n k : ℕ} (hko : Odd k) (hkn : k + 1 ≤ 2 * n) :
    ∃ F, HC (Mv k) (Board (2 * n - 1)) F := by
  obtain ⟨r, hr⟩ := hko
  have hko' : Odd (k : ℤ) := ⟨r, by omega⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · -- `k = 1`
    have h1 : (k : ℤ) = 1 := by omega
    have := (Inv.one).steps le_rfl odd_one le_rfl (n - 1)
    rw [h1, show 2 * (n : ℤ) - 1 = 1 + 2 * ((n - 1 : ℕ) : ℤ) by omega]
    exact ⟨_, this⟩
  · have e : (k : ℤ) = 2 * ((r : ℤ) + 1) - 1 := by omega
    rcases Nat.lt_or_ge (k + 1) (2 * n) with h | h
    · have h1 : Inv k (k + 2) := by
        have := Inv.first (n := (r : ℤ) + 1) (by omega)
        rwa [← e, show 2 * ((r : ℤ) + 1) + 1 = k + 2 by omega] at this
      have := h1.steps (by omega) hko' (by omega) (n - r - 2)
      rw [show (k : ℤ) + 2 + 2 * ((n - r - 2 : ℕ) : ℤ) = 2 * n - 1 by omega] at this
      exact ⟨_, this⟩
    · have := tight_board (n := (r : ℤ) + 1) (by omega)
      rw [← e] at this
      rw [show 2 * (n : ℤ) - 1 = k by omega]
      exact ⟨_, this⟩

/-- The `k`-prince graph of the `2n x 2n` board is Hamiltonian for each odd `k ≤ 2n - 1`. -/
theorem isHamiltonian_of_odd {n k : ℕ} (hn : 1 ≤ n) (hko : Odd k) (hkn : k ≤ 2 * n - 1) :
    (princeGraph k (2 * n)).IsHamiltonian := by
  obtain ⟨F, hF⟩ := exists_board_tour (n := n) hko (by omega)
  refine isHamiltonian_of_board (F := F) hko.pos (by omega) ?_
  push_cast; exact hF

/-- **Theorem (tours as sequences).** For `n ≥ 1` the `k`-prince has a closed tour of the
`2n x 2n` board if and only if `k` is odd and `k ≤ 2n - 1`. -/
theorem prince_closed_tour_iff (n k : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → Fin (2 * n) × Fin (2 * n), IsClosedTour k (2 * n) t) ↔
      Odd k ∧ k ≤ 2 * n - 1 :=
  ⟨fun ⟨_, h⟩ => h.odd_and_le hn,
    fun ⟨h1, h2⟩ => exists_tour_of_isHamiltonian (by omega) (isHamiltonian_of_odd hn h1 h2)⟩

/-- **Theorem (Hamiltonian cycles).** For `n ≥ 1` the graph of the `k`-prince on the `2n x 2n`
board is Hamiltonian if and only if `k` is odd and `k ≤ 2n - 1`. -/
theorem princeGraph_isHamiltonian_iff (n k : ℕ) (hn : 1 ≤ n) :
    (princeGraph k (2 * n)).IsHamiltonian ↔ Odd k ∧ k ≤ 2 * n - 1 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => isHamiltonian_of_odd hn h1 h2⟩
  obtain ⟨t, ht⟩ := exists_tour_of_isHamiltonian (by omega) h
  exact ht.odd_and_le hn

/-- **The open problem of the paper**, answered with yes: a closed tour of the `k`-prince on the
`2n x 2n` board exists for every odd `k ≤ 2n - 1`. -/
theorem mella_open_problem :
    ∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
      ∃ t : ℕ → Fin (2 * n) × Fin (2 * n), IsClosedTour k (2 * n) t :=
  fun n k hn h1 h2 => (prince_closed_tour_iff n k hn).2 ⟨h1, h2⟩

/-! ## Checks of the definitions on small boards -/

/-- `n = 1`, `k = 1`: the `2 x 2` board. -/
example : (princeGraph 1 (2 * 1)).IsHamiltonian :=
  (princeGraph_isHamiltonian_iff 1 1 le_rfl).2 ⟨odd_one, by norm_num⟩

/-- The 7-prince on the `8 x 8` board, the case in the title of the paper. -/
example : ∃ t : ℕ → Fin (2 * 4) × Fin (2 * 4), IsClosedTour 7 (2 * 4) t :=
  mella_open_problem 4 7 (by norm_num) (by decide) (by norm_num)

/-- A tour of the `2 x 2` board written out satisfies the definition. -/
example : IsClosedTour 1 2 (fun i => ![(0, 0), (1, 0), (1, 1), (0, 1)] (Fin.ofNat 4 i)) where
  closed := by decide
  once := by
    intro c
    refine ⟨if c = (0, 0) then 0 else if c = (1, 0) then 1 else if c = (1, 1) then 2 else 3, ?_, ?_⟩
    · revert c; decide
    · rintro j ⟨h1, h2⟩
      subst h2
      revert j; decide
  step := by decide

/-- Moves of the 3-prince on the `4 x 4` board: `(0, 0)` to `(1, 2)` is a move, `(0, 0)` to
`(1, 1)` (1-norm distance 2, less than 3) is not. -/
example : cellDist ((0, 0) : Fin 4 × Fin 4) (1, 2) = 3 ∧
    cellDist ((0, 0) : Fin 4 × Fin 4) (1, 1) ≠ 3 := by decide

end PrinceTours

#print axioms PrinceTours.prince_closed_tour_iff
#print axioms PrinceTours.princeGraph_isHamiltonian_iff
#print axioms PrinceTours.mella_open_problem
