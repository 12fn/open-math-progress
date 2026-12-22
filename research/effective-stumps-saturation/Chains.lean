import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
The abstract matching step of §3. A vertex is an oriented occurrence of a
required error. Its reverse represents the same error. The relation "step"
means directed reachability through the allowed graph.
-/
namespace Stumps
open Finset

variable {V : Type*} [DecidableEq V]

structure System (V : Type*) where
  rev : V → V
  inv : ∀ v, rev (rev v) = v
  ne : ∀ v, rev v ≠ v
  rank : V → ℕ
  step : V → V → Prop
  rises : ∀ {a b}, step a b → rank a < rank b
  back : ∀ {a b}, step a b → step (rev b) (rev a)

variable (G : System V)

/-- Both orientations of every selected error are present. -/
def Closed (S : Finset V) := ∀ x ∈ S, G.rev x ∈ S

/-- A matching whose set of incident vertices is exactly U.
An edge from x to y is permitted when x can lead to the reverse of y. -/
def Matching (U : Finset V) :=
  ∃ m : V → V, ∀ x ∈ U, m x ∈ U ∧ m (m x) = x ∧ m x ≠ x ∧
    m x ≠ G.rev x ∧ G.step x (G.rev (m x))

/-- Generate k disjoint paths, covering S, with internal joins using U.
An unused orientation is an exposed end. One can start a new path or
append a new error to a specified exposed end. -/
inductive Pack : Finset V → Finset V → ℕ → Prop
  | empty : Pack ∅ ∅ 0
  | start {S U k x} : Pack S U k → x ∉ S → G.rev x ∉ S →
      Pack (insert x (insert (G.rev x) S)) U (k+1)
  | extend {S U k x y} : Pack S U k → x ∉ S → G.rev x ∉ S →
      y ∈ S → y ∉ U → G.step y x →
      Pack (insert x (insert (G.rev x) S)) (insert (G.rev x) (insert y U)) k

variable {G} {S U : Finset V} {k : ℕ}

theorem Matching.add {x y : V} (h : Matching G U) (hx : G.rev x ∉ U)
    (hy : y ∉ U) (hne : y ≠ G.rev x) (link : G.step y x) :
    Matching G (insert (G.rev x) (insert y U)) := by
  obtain ⟨m, hm⟩ := h
  let f (z : V) := if z = G.rev x then y else if z = y then G.rev x else m z
  have ha : f (G.rev x) = y := by simp [f]
  have hb : f y = G.rev x := by simp [f, hne]
  have hsame : ∀ z ∈ U, f z = m z := by
    intro z hz
    have h₁ : z ≠ G.rev x := by rintro rfl; contradiction
    have h₂ : z ≠ y := by rintro rfl; contradiction
    simp [f, h₁, h₂]
  have hxy : y ≠ x := fun e => (G.rises link).ne (congrArg G.rank e)
  refine ⟨f, fun z hz => ?_⟩
  simp only [mem_insert] at hz
  rcases hz with rfl | rfl | hz
  · rw [ha, hb, G.inv]
    exact ⟨by simp, rfl, hne, hxy, G.back link⟩
  · rw [hb, ha, G.inv]
    exact ⟨by simp, rfl, Ne.symm hne, fun e => hxy (by
      simpa only [G.inv] using congrArg G.rev e.symm), link⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hm z hz
    rw [hsame z hz, hsame _ h₁]
    exact ⟨by simp [h₁], h₂, h₃, h₄, h₅⟩

theorem Pack.count (h : Pack G S U k) :
    U ⊆ S ∧ Matching G U ∧ S.card = U.card + 2*k := by
  induction h with
  | empty => exact ⟨Subset.rfl, ⟨id, by simp⟩, by simp⟩
  | @start S U k x _ hx hr ih =>
    obtain ⟨sub, hm, card⟩ := ih
    have ha : x ∉ insert (G.rev x) S := by simp [hx, Ne.symm (G.ne x)]
    refine ⟨sub.trans ((subset_insert ..).trans (subset_insert ..)), hm, ?_⟩
    rw [card_insert_of_notMem ha, card_insert_of_notMem hr]
    omega
  | @extend S U k x y _ hx hr hy hu link ih =>
    obtain ⟨sub, hm, card⟩ := ih
    have hne : y ≠ G.rev x := by rintro rfl; contradiction
    have ha : x ∉ insert (G.rev x) S := by simp [hx, Ne.symm (G.ne x)]
    have hb : G.rev x ∉ U := fun e => hr (sub e)
    have hc : G.rev x ∉ insert y U := by simp [hb, Ne.symm hne]
    refine ⟨?_, hm.add hb hu hne link, ?_⟩
    · intro z hz
      simp only [mem_insert] at *
      rcases hz with rfl | rfl | hz
      · simp
      · simp [hy]
      · simp [sub hz]
    · rw [card_insert_of_notMem ha, card_insert_of_notMem hr,
          card_insert_of_notMem hc, card_insert_of_notMem hu]
      omega


theorem Matching.decompose (closed : Closed G S) (sub : U ⊆ S)
    (hm : Matching G U) : ∃ k, Pack G S U k := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      have hU : U = ∅ := subset_empty.mp sub
      subst U
      exact ⟨0, .empty⟩
    obtain ⟨x, hx, top⟩ := S.exists_max_image G.rank hS
    obtain ⟨m, mat⟩ := hm
    have free : x ∉ U := by
      intro hu
      obtain ⟨h₁, _, _, _, h₂⟩ := mat x hu
      exact (G.rises h₂).not_ge (top _ (closed _ (sub h₁)))
    let T := (S.erase x).erase (G.rev x)
    have memT (z : V) : z ∈ T ↔ z ≠ G.rev x ∧ z ≠ x ∧ z ∈ S := by
      simp [T]
    have fresh : x ∉ T := by simp [memT]
    have fresh' : G.rev x ∉ T := by simp [memT]
    have smaller : T ⊂ S :=
      ⟨fun z hz => ((memT z).mp hz).2.2, fun h => fresh (h hx)⟩
    have whole : insert x (insert (G.rev x) T) = S := by
      dsimp [T]
      rw [insert_erase (mem_erase.mpr ⟨G.ne x, closed x hx⟩), insert_erase hx]
    have closedT : Closed G T := by
      intro z hz
      obtain ⟨hr, hn, hs⟩ := (memT z).mp hz
      apply (memT _).mpr
      exact ⟨fun e => hn (by simpa only [G.inv] using congrArg G.rev e),
        fun e => hr (by simpa only [G.inv] using congrArg G.rev e), closed z hs⟩
    by_cases paired : G.rev x ∈ U
    · let y := m (G.rev x)
      obtain ⟨hy, he, hne, _, _⟩ := mat _ paired
      have hyT : y ∈ T := (memT _).mpr ⟨hne, fun e => free (e ▸ hy), sub hy⟩
      let W := (U.erase (G.rev x)).erase y
      have memW (z : V) : z ∈ W ↔ z ≠ y ∧ z ≠ G.rev x ∧ z ∈ U := by
        simp [W]
      have subW : W ⊆ T := by
        intro z hz
        obtain ⟨_, hr, hu⟩ := (memW z).mp hz
        exact (memT _).mpr ⟨hr, fun e => free (e ▸ hu), sub hu⟩
      have hmW : Matching G W := by
        refine ⟨m, fun z hz => ?_⟩
        obtain ⟨hn, hr, hu⟩ := (memW z).mp hz
        obtain ⟨hmz, hez, rest⟩ := mat z hu
        refine ⟨(memW _).mpr ⟨?_, ?_, hmz⟩, hez, rest⟩
        · intro e
          exact hr (hez.symm.trans ((congrArg m e).trans he))
        · intro e
          exact hn (hez.symm.trans (congrArg m e))
      obtain ⟨k, h⟩ := ih T smaller closedT subW hmW
      have back : G.step y x := by
        have hstep := (mat _ hy).2.2.2.2
        rw [he, G.inv] at hstep
        exact hstep
      have joins : insert (G.rev x) (insert y W) = U := by
        dsimp [W]
        rw [insert_erase (mem_erase.mpr ⟨hne, hy⟩), insert_erase paired]
      have hp := h.extend fresh fresh' hyT (by simp [memW]) back
      rw [whole, joins] at hp
      exact ⟨k, hp⟩
    · have subT : U ⊆ T := by
        intro z hz
        exact (memT _).mpr ⟨fun e => paired (e ▸ hz), fun e => free (e ▸ hz), sub hz⟩
      obtain ⟨k, h⟩ := ih T smaller closedT subT ⟨m, mat⟩
      have hp := h.start fresh fresh'
      rw [whole] at hp
      exact ⟨k+1, hp⟩

theorem exact_packing (closed : Closed G S) :
    Pack G S U k ↔ U ⊆ S ∧ Matching G U ∧ S.card = U.card + 2*k := by
  refine ⟨Pack.count, ?_⟩
  rintro ⟨sub, hm, hc⟩
  obtain ⟨j, hj⟩ := hm.decompose closed sub
  have := hj.count.2.2
  have e : j = k := by omega
  exact e ▸ hj


/-- A nonempty directed path, represented by its first and last vertices
and the set of all orientations it covers. Only right appends are primitive. -/
inductive Chain (G : System V) : V → V → Finset V → Prop
  | one (x : V) : Chain G x x {x, G.rev x}
  | snoc {a b c T} : Chain G a b T → G.step b c → c ∉ T → G.rev c ∉ T →
      Chain G a c (insert c (insert (G.rev c) T))

variable {a b x y : V}

lemma Chain.prepend (h : Chain G a b S) (hxa : G.step x a)
    (hx : x ∉ S) (hr : G.rev x ∉ S) :
    Chain G x b (insert x (insert (G.rev x) S)) := by
  induction h with
  | one =>
    simp only [mem_insert, mem_singleton, not_or] at hx hr
    have ha : a ∉ ({x, G.rev x} : Finset V) := by
      simp [Ne.symm hx.1, Ne.symm hr.1]
    have ha' : G.rev a ∉ ({x, G.rev x} : Finset V) := by
      simp [Ne.symm hx.2, Ne.symm hr.2]
    have e : insert x (insert (G.rev x) ({a, G.rev a} : Finset V)) =
        insert a (insert (G.rev a) {x, G.rev x}) := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    rw [e]
    exact (Chain.one _).snoc hxa ha ha'
  | @snoc b c T _ link hc hc' ih =>
    simp only [mem_insert, not_or] at hx hr
    have h₁ : c ∉ insert x (insert (G.rev x) T) := by
      simp [Ne.symm hx.1, Ne.symm hr.1, hc]
    have h₂ : G.rev c ∉ insert x (insert (G.rev x) T) := by
      simp [Ne.symm hx.2.1, Ne.symm hr.2.1, hc']
    have e : insert x (insert (G.rev x) (insert c (insert (G.rev c) T))) =
        insert c (insert (G.rev c) (insert x (insert (G.rev x) T))) := by
      ext; simp only [mem_insert]; tauto
    rw [e]
    exact (ih hx.2.2 hr.2.2).snoc link h₁ h₂

/-- A disjoint union of k actual directed paths, with exposed ends A. -/
inductive Partition (G : System V) : Finset V → Finset V → ℕ → Prop
  | empty : Partition G ∅ ∅ 0
  | cons {a b T S A k} : Chain G a b T → Partition G S A k → Disjoint T S →
      Partition G (T ∪ S) (insert (G.rev a) (insert b A)) (k+1)

variable {A : Finset V}

lemma Chain.ends (h : Chain G a b S) : G.rev a ∈ S ∧ b ∈ S := by
  induction h with
  | one => simp
  | snoc _ _ _ _ ih => simp [ih.1]

lemma Chain.distinct (h : Chain G a b S) : G.rev a ≠ b := by
  cases h with
  | one => exact G.ne _
  | snoc h _ hf _ => exact fun e => hf (e ▸ h.ends.1)

lemma Partition.ends (h : Partition G S A k) : A ⊆ S := by
  induction h with
  | empty => exact Subset.rfl
  | cons path _ _ ih =>
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact mem_union_left _ path.ends.1
    · exact mem_union_left _ path.ends.2
    · exact mem_union_right _ (ih hz)

lemma Partition.grow (h : Partition G S A k) (hx : x ∉ S) (hr : G.rev x ∉ S)
    (hy : y ∈ A) (link : G.step y x) :
    Partition G (insert x (insert (G.rev x) S)) (insert x (A.erase y)) k := by
  induction h with
  | empty => simp at hy
  | @cons a b T S A k path tail dis ih =>
    simp only [mem_union, not_or] at hx hr
    have d₁ : Disjoint (insert x (insert (G.rev x) T)) S := by
      simp [hx.2, hr.2, dis]
    have eq₁ : insert x (insert (G.rev x) (T ∪ S)) =
        insert x (insert (G.rev x) T) ∪ S := by simp
    have hne : G.rev a ≠ b := path.distinct
    have hL : G.rev a ∉ A := fun e => disjoint_left.mp dis path.ends.1 (tail.ends e)
    have hR : b ∉ A := fun e => disjoint_left.mp dis path.ends.2 (tail.ends e)
    simp only [mem_insert] at hy
    rcases hy with hy | hy | hy
    · subst y
      have l := path.prepend (x := G.rev x) (by simpa only [G.inv] using G.back link) hr.1 (by rw [G.inv]; exact hx.1)
      rw [G.inv, insert_comm] at l
      have e : (insert (G.rev a) (insert b A)).erase (G.rev a) = insert b A :=
        erase_insert (by simp [hne, hL])
      rw [e, eq₁]
      simpa only [G.inv] using Partition.cons l tail d₁
    · subst y
      have l := path.snoc link hx.1 hr.1
      have e : (insert (G.rev a) (insert b A)).erase b = insert (G.rev a) A := by
        rw [erase_insert_of_ne hne, erase_insert hR]
      rw [e, eq₁, insert_comm x (G.rev a)]
      exact .cons l tail d₁
    · have d₂ : Disjoint T (insert x (insert (G.rev x) S)) := by
        simp [hx.1, hr.1, dis]
      have e : insert x (insert (G.rev x) (T ∪ S)) =
          T ∪ insert x (insert (G.rev x) S) := by
        ext; simp only [mem_union, mem_insert]; tauto
      have hya : y ≠ G.rev a := by rintro rfl; contradiction
      have hyb : y ≠ b := by rintro rfl; contradiction
      rw [e, erase_insert_of_ne (Ne.symm hya), erase_insert_of_ne (Ne.symm hyb),
          insert_comm x (G.rev a), insert_comm x b]
      exact .cons path (ih hx.2 hr.2 hy) d₂


theorem Pack.realize (h : Pack G S U k) : Partition G S (S \ U) k := by
  induction h with
  | empty => simpa using (Partition.empty (G := G))
  | @start S U k x h hx hr ih =>
    have sub := h.count.1
    have hx' : x ∉ U := fun e => hx (sub e)
    have hr' : G.rev x ∉ U := fun e => hr (sub e)
    have dis : Disjoint ({x, G.rev x} : Finset V) S := by simp [hx, hr]
    have hp := Partition.cons (Chain.one x) ih dis
    have eq : insert x (insert (G.rev x) S) \ U =
        insert (G.rev x) (insert x (S \ U)) := by
      ext z
      by_cases e : z = x
      · subst z; simp [hx']
      by_cases e' : z = G.rev x
      · subst z; simp [hr']
      simp [e, e']
    rw [eq]
    simpa using hp
  | @extend S U k x y h hx hr hy hu link ih =>
    have hx' : x ∉ U := fun e => hx (h.count.1 e)
    have hxy : x ≠ y := by rintro rfl; contradiction
    have hxr := Ne.symm (G.ne x)
    have eq : insert x (insert (G.rev x) S) \ insert (G.rev x) (insert y U) =
        insert x ((S \ U).erase y) := by
      ext z
      by_cases e : z = x
      · subst z; simp [hx', hxy, hxr]
      by_cases e' : z = G.rev x
      · subst z; simp [hr, G.ne x]
      simp only [mem_insert, mem_sdiff, mem_erase]
      tauto
    rw [eq]
    exact ih.grow hx hr (mem_sdiff.mpr ⟨hy, hu⟩) link

theorem realize_matching (closed : Closed G S) (sub : U ⊆ S)
    (hm : Matching G U) :
    ∃ j, Partition G S (S \ U) j ∧ S.card = U.card + 2*j := by
  obtain ⟨j, hj⟩ := hm.decompose closed sub
  exact ⟨j, hj.realize, hj.count.2.2⟩

lemma Chain.add_to {T : Finset V} (h : Chain G a b T)
    (dis : Disjoint T S) (p : Pack G S U k) :
    ∃ W, Pack G (T ∪ S) W (k+1) ∧ b ∉ W := by
  induction h with
  | one =>
    have hx : a ∉ S := disjoint_left.mp dis (by simp)
    have hr : G.rev a ∉ S := disjoint_left.mp dis (by simp)
    exact ⟨U, by simpa using p.start hx hr, fun e => hx (p.count.1 e)⟩
  | @snoc b c T h link hc hr ih =>
    simp only [disjoint_insert_left] at dis
    obtain ⟨W, hp, hb⟩ := ih dis.2.2
    have hx : c ∉ T ∪ S := by simp [hc, dis.1]
    have hx' : G.rev c ∉ T ∪ S := by simp [hr, dis.2.1]
    have hin : b ∈ T ∪ S := mem_union_left _ h.ends.2
    have ne : c ≠ b := fun e => hx (e.symm ▸ hin)
    have no : c ∉ W := fun e => hx (hp.count.1 e)
    exact ⟨insert (G.rev c) (insert b W), by simpa using hp.extend hx hx' hin hb link,
      by simp [ne, no, Ne.symm (G.ne c)]⟩

theorem Partition.to_matching (h : Partition G S A k) :
    ∃ U, U ⊆ S ∧ Matching G U ∧ S.card = U.card + 2*k := by
  suffices ∃ U, Pack G S U k by
    obtain ⟨U, hp⟩ := this
    exact ⟨U, hp.count⟩
  induction h with
  | empty => exact ⟨∅, .empty⟩
  | cons path _ dis ih =>
    obtain ⟨U, hp⟩ := ih
    obtain ⟨W, hw, _⟩ := path.add_to dis hp
    exact ⟨W, hw⟩

theorem path_matching_iff (closed : Closed G S) (k : ℕ) :
    (∃ A, Partition G S A k) ↔
    ∃ U, U ⊆ S ∧ Matching G U ∧ S.card = U.card + 2*k := by
  constructor
  · rintro ⟨A, hp⟩
    exact hp.to_matching
  · rintro ⟨U, h⟩
    exact ⟨_, ((exact_packing closed).mpr h).realize⟩

#print axioms exact_packing
#print axioms realize_matching
#print axioms path_matching_iff
end Stumps
