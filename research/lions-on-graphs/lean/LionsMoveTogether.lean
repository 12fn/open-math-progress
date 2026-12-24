import Mathlib

/-!
# Lions and contamination: sometimes lions must move together

The game is the one of D. Bertschinger, M. M. Reddy and E. Mann, *Lions and Contamination:
Monotone Clearings*, SWAT 2022, page 17:2. Theorem 3.6 there says that a polite clearing with `k`
lions can be turned into a non-stacked clearing with `k` lions. Open Question 2 asks whether the
converse is true. It is false for every `k ≥ 2` (`nonStacked_but_not_polite`).
-/

namespace Lions

/-! ## The game -/

section Game

variable {V : Type*} {k : ℕ}

/-- Some lion walks along the edge `u v`, in one of the two directions, in the step in which the
lions go from the places `p` to the places `q`. -/
def EdgeUsed (p q : Fin k → V) (u v : V) : Prop :=
  ∃ l, (p l = u ∧ q l = v) ∨ (p l = v ∧ q l = u)

/-- `Dirty G pos t v`: the vertex `v` is contaminated at time `t`, if lion `l` is on the vertex
`pos t l` at time `t`.

* At the start exactly the vertices without a lion are dirty.
* After a step `v` is dirty if no lion is on `v` after the step, and `v` was dirty before the step
  or dirt came from a neighbour `u`: `u` was dirty before the step and no lion used the edge
  `u v` in the step. -/
def Dirty (G : SimpleGraph V) (pos : ℕ → Fin k → V) : ℕ → V → Prop
  | 0, v => ∀ l, pos 0 l ≠ v
  | t + 1, v => (∀ l, pos (t + 1) l ≠ v) ∧
      (Dirty G pos t v ∨
        ∃ u, G.Adj u v ∧ Dirty G pos t u ∧ ¬ EdgeUsed (pos t) (pos (t + 1)) u v)

/-- The walks `pos` of `k` lions clear the graph `G` in `T` steps: in each step every lion stays or
walks along an edge, and at time `T` no vertex is dirty. -/
structure IsClearing (G : SimpleGraph V) (pos : ℕ → Fin k → V) (T : ℕ) : Prop where
  walk : ∀ t < T, ∀ l, pos (t + 1) l = pos t l ∨ G.Adj (pos t l) (pos (t + 1) l)
  clean : ∀ v, ¬ Dirty G pos T v

/-- Polite: in each of the `T` steps at most one lion moves. -/
def Polite (pos : ℕ → Fin k → V) (T : ℕ) : Prop :=
  ∀ t < T, ∀ l l', pos (t + 1) l ≠ pos t l → pos (t + 1) l' ≠ pos t l' → l = l'

/-- Non-stacked: at each of the times `0, …, T` no two lions are on the same vertex. -/
def NonStacked (pos : ℕ → Fin k → V) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ l l', pos t l = pos t l' → l = l'

/-- `G` has a polite clearing with `k` lions. (The lions may share vertices.) -/
def HasPoliteClearing (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : ℕ → Fin k → V) (T : ℕ), IsClearing G pos T ∧ Polite pos T

/-- `G` has a non-stacked clearing with `k` lions. (Many lions may move in one step.) -/
def HasNonStackedClearing (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : ℕ → Fin k → V) (T : ℕ), IsClearing G pos T ∧ NonStacked pos T

end Game

/-- The graph `G_k` on the `k + 3` vertices `0, 1, …, k + 2`: the complete graph without the three
edges of the triangle `0 1 2` and without the edge `3 4`. -/
def lionGraph (k : ℕ) : SimpleGraph (Fin (k + 3)) where
  Adj a b := a ≠ b ∧ ¬ (a.val ≤ 2 ∧ b.val ≤ 2) ∧
    ¬ ((a.val = 3 ∨ a.val = 4) ∧ (b.val = 3 ∨ b.val = 4))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.1 h'.symm, fun h' => h.2.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## Small tests of the definitions -/

section Tests

variable {V : Type*} {k : ℕ} {G : SimpleGraph V} {pos : ℕ → Fin k → V}

/-- A vertex with a lion is never dirty. -/
theorem not_dirty_of_lion (t : ℕ) (l : Fin k) : ¬ Dirty G pos t (pos t l) := by
  cases t with
  | zero => exact fun h => h l rfl
  | succ t => exact fun h => h.1 l rfl

/-- When everything is clean, it stays clean. -/
theorem clean_succ {t : ℕ} (h : ∀ v, ¬ Dirty G pos t v) : ∀ v, ¬ Dirty G pos (t + 1) v := by
  rintro v ⟨-, h' | ⟨u, -, h', -⟩⟩
  exacts [h v h', h u h']

/-- One lion clears a path: it walks from one end to the other. This needs the rule that no dirt
passes the edge that the lion uses. -/
theorem path_one_lion (n : ℕ) : ∃ (pos : ℕ → Fin 1 → Fin (n + 1)) (T : ℕ),
    IsClearing (SimpleGraph.pathGraph (n + 1)) pos T ∧ Polite pos T ∧ NonStacked pos T := by
  let pos : ℕ → Fin 1 → Fin (n + 1) := fun t _ => ⟨min t n, by omega⟩
  have key : ∀ t ≤ n, ∀ v, Dirty (SimpleGraph.pathGraph (n + 1)) pos t v → t < v.val := by
    intro t
    induction t with
    | zero =>
      intro _ v hv
      have := hv 0
      simp only [pos, ne_eq, Fin.ext_iff] at this
      omega
    | succ t ih =>
      rintro ht v ⟨h0, h⟩
      have h0 := h0 0
      simp only [pos, ne_eq, Fin.ext_iff] at h0
      rcases h with h | ⟨u, huv, hu, hused⟩
      · have := ih (by omega) v h
        omega
      · have := ih (by omega) u hu
        rw [SimpleGraph.pathGraph_adj] at huv
        by_contra hlt
        exact hused ⟨0, Or.inr ⟨Fin.ext (by simp only [pos]; omega),
          Fin.ext (by simp only [pos]; omega)⟩⟩
  refine ⟨pos, n, ⟨fun t ht l => Or.inr ?_, fun v hv => ?_⟩, fun _ _ l l' _ _ => ?_,
    fun _ _ l l' _ => ?_⟩
  · rw [SimpleGraph.pathGraph_adj]
    simp only [pos]
    omega
  · have := key n le_rfl v hv
    omega
  all_goals exact Subsingleton.elim l l'

/-- Dirt comes back: on the path `0 1 2` a lion goes from `1` to `0`. Then `1` was clean and is
dirty after the step, because of `2`. -/
theorem path_recontamination (pos : ℕ → Fin 1 → Fin 3) (h0 : pos 0 0 = 1) (h1 : pos 1 0 = 0) :
    ¬ Dirty (SimpleGraph.pathGraph 3) pos 0 1 ∧ Dirty (SimpleGraph.pathGraph 3) pos 1 1 := by
  refine ⟨fun h => h 0 h0, ?_, Or.inr ⟨2, ?_, ?_, ?_⟩⟩
  · intro l
    rw [Subsingleton.elim l 0, h1]
    decide
  · rw [SimpleGraph.pathGraph_adj]
    decide
  · intro l
    rw [Subsingleton.elim l 0, h0]
    decide
  · rintro ⟨l, h⟩
    rw [Subsingleton.elim l 0, h0, h1] at h
    revert h
    decide

/-- For `k = 2` the graph is the complete bipartite graph `K_{2,3}`. -/
theorem lionGraph_two :
    Nonempty (lionGraph 2 ≃g completeBipartiteGraph (Fin 3) (Fin 2)) := by
  refine ⟨⟨(finSumFinEquiv (m := 3) (n := 2)).symm, ?_⟩⟩
  intro a b
  obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective a
  obtain ⟨b, rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  revert a b
  simp only [lionGraph, finSumFinEquiv]
  rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp

/-- The graph is connected. -/
theorem lionGraph_connected {k : ℕ} (hk : 2 ≤ k) : (lionGraph k).Connected := by
  have h0 : ∀ a : Fin (k + 3), (lionGraph k).Reachable a ⟨0, by omega⟩ := by
    intro a
    have h3 : (lionGraph k).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ := by
      simp [lionGraph]
    by_cases ha : a.val ≤ 2
    · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) h3.reachable
      simp only [lionGraph, ne_eq, Fin.ext_iff]
      omega
    · refine SimpleGraph.Adj.reachable ?_
      simp only [lionGraph, ne_eq, Fin.ext_iff]
      omega
  have : Nonempty (Fin (k + 3)) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

end Tests

/-! ## Polite lions always leave two dirty vertices -/

section Polite

variable {V : Type*} {k : ℕ} {G : SimpleGraph V} {pos : ℕ → Fin k → V}

/-- With at least `k + 3` vertices, three of them have no lion. -/
theorem three_free [Fintype V] (hcard : k + 3 ≤ Fintype.card V) (p : Fin k → V) :
    ∃ x y z : V, (∀ l, p l ≠ x) ∧ (∀ l, p l ≠ y) ∧ (∀ l, p l ≠ z) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  have h1 : (Finset.univ.image p).card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := p)
  have h2 : 2 < ((Finset.univ.image p)ᶜ).card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨x, hx, y, hy, z, hz, h⟩ := Finset.two_lt_card.1 h2
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx hy hz
  exact ⟨x, y, z, hx, hy, hz, h⟩

/-- One polite step, in which a lion goes to a dirty vertex `a`, and `b` is another dirty vertex.
A vertex `z` that is clean and without a lion after the step is not joined to `b`, and it is
joined to `a` only if the lion came from `z`. -/
theorem clean_free {t : ℕ} {l : Fin k} {a b z : V}
    (hpol : ∀ l l', pos (t + 1) l ≠ pos t l → pos (t + 1) l' ≠ pos t l' → l = l')
    (hl : pos (t + 1) l = a) (hab : a ≠ b) (ha : Dirty G pos t a) (hb : Dirty G pos t b)
    (hfree : ∀ l, pos (t + 1) l ≠ z) (hz : ¬ Dirty G pos (t + 1) z) :
    z ≠ a ∧ z ≠ b ∧ ¬ G.Adj b z ∧ (G.Adj a z → z = pos t l) := by
  have hz0 : ¬ Dirty G pos t z := fun h => hz ⟨hfree, Or.inl h⟩
  have hmove : pos (t + 1) l ≠ pos t l := by
    intro h
    rw [hl] at h
    rw [h] at ha
    exact not_dirty_of_lion t l ha
  have key : ∀ w, Dirty G pos t w → G.Adj w z → w = a ∧ z = pos t l := by
    intro w hw hwz
    have hused : EdgeUsed (pos t) (pos (t + 1)) w z := by
      by_contra h
      exact hz ⟨hfree, Or.inr ⟨w, hwz, hw, h⟩⟩
    obtain ⟨m, ⟨-, h⟩ | ⟨h1, h2⟩⟩ := hused
    · exact absurd h (hfree m)
    · have hm : m = l := hpol m l (by rw [h1, h2]; exact hwz.ne) hmove
      subst hm
      exact ⟨h2.symm.trans hl, h1.symm⟩
  refine ⟨?_, ?_, fun h => hab (key b hb h).1.symm, fun h => (key a ha h).2⟩
  · rintro rfl
    exact hz0 ha
  · rintro rfl
    exact hz0 hb

/-- **The invariant.** Let `G` have at least `k + 3` vertices, and suppose that there are no four
different vertices `a, x, b, y` such that none of the pairs `a x`, `x b`, `b y` is an edge. If at
most one of `k` lions moves in each step, there are at least two dirty vertices at every time. -/
theorem two_dirty [Fintype V] (hcard : k + 3 ≤ Fintype.card V)
    (hG : ∀ a x b y : V, a ≠ x → a ≠ b → a ≠ y → x ≠ b → x ≠ y → b ≠ y →
      G.Adj a x ∨ G.Adj x b ∨ G.Adj b y)
    {T : ℕ} (hpol : Polite pos T) :
    ∀ t ≤ T, ∃ a b, a ≠ b ∧ Dirty G pos t a ∧ Dirty G pos t b := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨x, y, -, hx, hy, -, hxy, -⟩ := three_free hcard (pos 0)
    exact ⟨x, y, hxy, hx, hy⟩
  | succ t ih =>
    intro ht
    obtain ⟨a, b, hab, ha, hb⟩ := ih (by omega)
    have hpol := hpol t (by omega)
    by_contra hcon
    have huniq : ∀ v w, v ≠ w → Dirty G pos (t + 1) v → ¬ Dirty G pos (t + 1) w :=
      fun v w hvw hv hw => hcon ⟨v, w, hvw, hv, hw⟩
    -- two vertices are clean and without a lion after the step
    obtain ⟨x, y, hxy, hx, hy, hx', hy'⟩ : ∃ x y, x ≠ y ∧ (∀ l, pos (t + 1) l ≠ x) ∧
        (∀ l, pos (t + 1) l ≠ y) ∧ ¬ Dirty G pos (t + 1) x ∧ ¬ Dirty G pos (t + 1) y := by
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := three_free hcard (pos (t + 1))
      by_cases h : Dirty G pos (t + 1) x
      · exact ⟨y, z, hyz, hy, hz, huniq x y hxy h, huniq x z hxz h⟩
      · by_cases h' : Dirty G pos (t + 1) y
        · exact ⟨x, z, hxz, hx, hz, h, huniq y z hyz h'⟩
        · exact ⟨x, y, hxy, hx, hy, h, h'⟩
    -- the contradiction, if a lion comes to `a`
    have main : ∀ a b, a ≠ b → Dirty G pos t a → Dirty G pos t b →
        ∀ l, pos (t + 1) l ≠ a := by
      intro a b hab ha hb l hl
      obtain ⟨xa, xb, nx, ux⟩ := clean_free hpol hl hab ha hb hx hx'
      obtain ⟨ya, yb, ny, uy⟩ := clean_free hpol hl hab ha hb hy hy'
      by_cases h : G.Adj a x
      · have h' : ¬ G.Adj a y := fun h' => hxy ((ux h).trans (uy h').symm)
        rcases hG a y b x ya.symm hab xa.symm yb hxy.symm xb.symm with h1 | h1 | h1
        exacts [h' h1, ny h1.symm, nx h1]
      · rcases hG a x b y xa.symm hab ya.symm xb hxy yb.symm with h1 | h1 | h1
        exacts [h h1, nx h1.symm, ny h1]
    exact hcon ⟨a, b, hab, ⟨main a b hab ha hb, Or.inl ha⟩, main b a hab.symm hb ha, Or.inl hb⟩

/-- A general criterion: such a graph has no polite clearing with `k` lions. -/
theorem no_polite_clearing [Fintype V] (hcard : k + 3 ≤ Fintype.card V)
    (hG : ∀ a x b y : V, a ≠ x → a ≠ b → a ≠ y → x ≠ b → x ≠ y → b ≠ y →
      G.Adj a x ∨ G.Adj x b ∨ G.Adj b y) : ¬ HasPoliteClearing G k := by
  rintro ⟨pos, T, hc, hp⟩
  obtain ⟨a, -, -, ha, -⟩ := two_dirty (G := G) hcard hG hp T le_rfl
  exact hc.clean a ha

end Polite

/-- `G_k` has no polite clearing with `k` lions, not even with stacking. -/
theorem lionGraph_not_polite (k : ℕ) : ¬ HasPoliteClearing (lionGraph k) k := by
  refine no_polite_clearing (by simp) fun a x b y h1 h2 h3 h4 h5 h6 => ?_
  simp only [lionGraph, ne_eq, Fin.ext_iff] at *
  omega

/-! ## The clearings -/

/-- The walks of the `k` lions on `G_k`. Lions `0` and `1` go `3, 0 → 1, 4 → 3, 2 → 0, 4`.
Lion `l ≥ 2` stays on the vertex `l + 3`. -/
def together (t l : ℕ) : ℕ :=
  if l = 0 then (if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 3 else 0)
  else if l = 1 then (if t = 0 then 0 else if t = 1 then 4 else if t = 2 then 2 else 4)
  else l + 3

/-- For `k ≥ 2` the graph `G_k` has a non-stacked clearing with `k` lions, in three steps. -/
theorem lionGraph_nonStacked {k : ℕ} (hk : 2 ≤ k) : HasNonStackedClearing (lionGraph k) k := by
  have hlt : ∀ t (l : Fin k), together t l < k + 3 := by
    intro t l
    unfold together
    split_ifs <;> omega
  let pos : ℕ → Fin k → Fin (k + 3) := fun t l => ⟨together t l, hlt t l⟩
  -- which vertices can be dirty
  have free : ∀ t (v : Fin (k + 3)), (∀ l, pos t l ≠ v) →
      together t 0 ≠ v ∧ together t 1 ≠ v ∧ v.val ≤ 4 := by
    intro t v h
    refine ⟨fun h' => h ⟨0, by omega⟩ (Fin.ext h'), fun h' => h ⟨1, by omega⟩ (Fin.ext h'), ?_⟩
    by_contra hv
    refine h ⟨v.val - 3, by omega⟩ (Fin.ext ?_)
    simp only [pos, together]
    split_ifs <;> omega
  have used : ∀ t (u v : Fin (k + 3)), ¬ EdgeUsed (pos t) (pos (t + 1)) u v →
      ¬ (together t 0 = v ∧ together (t + 1) 0 = u) ∧
      ¬ (together t 1 = v ∧ together (t + 1) 1 = u) := fun t u v h =>
    ⟨fun h' => h ⟨⟨0, by omega⟩, Or.inr ⟨Fin.ext h'.1, Fin.ext h'.2⟩⟩,
      fun h' => h ⟨⟨1, by omega⟩, Or.inr ⟨Fin.ext h'.1, Fin.ext h'.2⟩⟩⟩
  have d0 : ∀ v, Dirty (lionGraph k) pos 0 v → v.val = 1 ∨ v.val = 2 ∨ v.val = 4 := by
    intro v h
    have := free 0 v h
    simp [together] at this
    omega
  have d1 : ∀ v, Dirty (lionGraph k) pos 1 v → v.val = 2 ∨ v.val = 3 := by
    rintro v ⟨h, h'⟩
    have hf := free 1 v h
    simp [together] at hf
    rcases h' with h' | ⟨u, huv, hu, hn⟩
    · have := d0 v h'
      omega
    · have := d0 u hu
      have hn := used 0 u v hn
      simp [together] at hn
      simp only [lionGraph] at huv
      omega
  have d2 : ∀ v, Dirty (lionGraph k) pos 2 v → v.val = 0 := by
    rintro v ⟨h, h'⟩
    have hf := free 2 v h
    simp [together] at hf
    rcases h' with h' | ⟨u, huv, hu, hn⟩
    · have := d1 v h'
      omega
    · have := d1 u hu
      have hn := used 1 u v hn
      simp [together] at hn
      simp only [lionGraph] at huv
      omega
  have d3 : ∀ v, ¬ Dirty (lionGraph k) pos 3 v := by
    rintro v ⟨h, h'⟩
    have hf := free 3 v h
    simp [together] at hf
    rcases h' with h' | ⟨u, huv, hu, hn⟩
    · have := d2 v h'
      omega
    · have := d2 u hu
      have hn := used 2 u v hn
      simp [together] at hn
      simp only [lionGraph] at huv
      omega
  refine ⟨pos, 3, ⟨fun t ht l => ?_, d3⟩, fun t ht l l' h => ?_⟩
  · obtain ⟨l, hl⟩ := l
    simp only [lionGraph, pos, ne_eq, Fin.ext_iff, together]
    interval_cases t <;> split_ifs <;> first | omega | simp
  · simp only [pos, Fin.ext_iff, together] at h ⊢
    interval_cases t <;> simp at h <;> split_ifs at h <;> omega

/-- The walks of `k + 1` polite lions on `G_k`. Lions `0` and `1` stay on `3` and `4`, lion `2`
goes `0 → 3 → 1 → 3 → 2`, and lion `l ≥ 3` stays on the vertex `l + 2`. -/
def oneMore (t l : ℕ) : ℕ :=
  if l = 2 then (if t = 0 then 0 else if t = 1 then 3 else if t = 2 then 1
    else if t = 3 then 3 else 2)
  else if l ≤ 1 then l + 3 else l + 2

/-- One more lion is enough for polite lions. -/
theorem lionGraph_polite_succ {k : ℕ} (hk : 2 ≤ k) :
    HasPoliteClearing (lionGraph k) (k + 1) := by
  have hlt : ∀ t (l : Fin (k + 1)), oneMore t l < k + 3 := by
    intro t l
    unfold oneMore
    split_ifs <;> omega
  let pos : ℕ → Fin (k + 1) → Fin (k + 3) := fun t l => ⟨oneMore t l, hlt t l⟩
  have free : ∀ t (v : Fin (k + 3)), (∀ l, pos t l ≠ v) → oneMore t 2 ≠ v ∧ v.val ≤ 2 := by
    intro t v h
    refine ⟨fun h' => h ⟨2, by omega⟩ (Fin.ext h'), ?_⟩
    by_contra hv
    by_cases hv' : v.val ≤ 4
    · refine h ⟨v.val - 3, by omega⟩ (Fin.ext ?_)
      simp only [pos, oneMore]
      split_ifs <;> omega
    · refine h ⟨v.val - 2, by omega⟩ (Fin.ext ?_)
      simp only [pos, oneMore]
      split_ifs <;> omega
  -- only `0, 1, 2` can be dirty, and there are no edges between them
  have low : ∀ t v, Dirty (lionGraph k) pos t v → oneMore t 2 ≠ v ∧ v.val ≤ 2 := by
    intro t v h
    cases t with
    | zero => exact free 0 v h
    | succ t => exact free (t + 1) v h.1
  have back : ∀ t v, Dirty (lionGraph k) pos (t + 1) v → Dirty (lionGraph k) pos t v := by
    rintro t v h
    rcases h.2 with h' | ⟨u, huv, hu, -⟩
    · exact h'
    · exact absurd ⟨(low t u hu).2, (low (t + 1) v h).2⟩ huv.2.1
  refine ⟨pos, 4, ⟨fun t ht l => ?_, fun v h4 => ?_⟩, fun t ht l l' h h' => ?_⟩
  · obtain ⟨l, hl⟩ := l
    simp only [lionGraph, pos, ne_eq, Fin.ext_iff, oneMore]
    interval_cases t <;> split_ifs <;> first | omega | simp
  · have h2 := back 2 v (back 3 v h4)
    have h0 := back 0 v (back 1 v h2)
    have a4 := low 4 v h4
    have a2 := low 2 v h2
    have a0 := low 0 v h0
    simp [oneMore] at a4 a2 a0
    omega
  · have key : ∀ l : Fin (k + 1), pos (t + 1) l ≠ pos t l → l.val = 2 := by
      intro l h
      by_contra hl
      exact h (Fin.ext (by simp only [pos, oneMore, if_neg hl]))
    exact Fin.ext ((key l h).trans (key l' h').symm)

/-! ## The theorems -/

/-- **Theorem.** For every `k ≥ 2` the graph `G_k` on `k + 3` vertices has a non-stacked clearing
with `k` lions, but no polite clearing with `k` lions. With `k + 1` lions it has one. -/
theorem nonStacked_but_not_polite (k : ℕ) (hk : 2 ≤ k) :
    HasNonStackedClearing (lionGraph k) k ∧ ¬ HasPoliteClearing (lionGraph k) k ∧
      HasPoliteClearing (lionGraph k) (k + 1) :=
  ⟨lionGraph_nonStacked hk, lionGraph_not_polite k, lionGraph_polite_succ hk⟩

/-- **The converse of Theorem 3.6 is false**, also for connected graphs, and for every number
`k ≥ 2` of lions. -/
theorem converse_false (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → k ≤ n →
      HasNonStackedClearing G k → HasPoliteClearing G k := fun h =>
  lionGraph_not_polite k
    (h (k + 3) (lionGraph k) (lionGraph_connected hk) (by omega) (lionGraph_nonStacked hk))

end Lions

#print axioms Lions.path_one_lion
#print axioms Lions.path_recontamination
#print axioms Lions.lionGraph_two
#print axioms Lions.no_polite_clearing
#print axioms Lions.nonStacked_but_not_polite
#print axioms Lions.converse_false
