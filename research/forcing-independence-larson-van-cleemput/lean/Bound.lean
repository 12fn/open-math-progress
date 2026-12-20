import Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A lower bound from a minimal independent set which has no maximum extension. -/
open Finset SimpleGraph
namespace Forcing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]

/-- A single exchange, keeping track of the new vertex. -/
lemma replaceOne (ex : Exchange G) {I : Finset V} (hi : G.IsMaximumIndepSet I)
    {a : V} (ha : a ∈ I) :
    ∃ b ∉ I, G.Adj a b ∧ G.IsMaximumIndepSet (insert b (I.erase a)) := by
  obtain ⟨J, hj, keep, out⟩ := ex I hi a ha
  have nsub : ¬ J ⊆ I := fun h => out ((eqMax hj hi h).symm ▸ ha)
  obtain ⟨b, hb, miss⟩ := not_subset.mp nsub
  have sub : I.erase a ⊆ J := fun z hz =>
    keep z (mem_erase.mp hz).2 (mem_erase.mp hz).1
  have adj : G.Adj a b := by
    obtain ⟨w, hw, e⟩ := hasEdge hi miss
    by_cases h : w = a
    · exact h ▸ e.symm
    · exact False.elim (noEdge hj.isIndepSet hb (keep w hw h) e)
  have eq : insert b (I.erase a) = J := by
    apply eq_of_subset_of_card_le (insert_subset hb sub)
    rw [card_insert_of_notMem (fun h => miss (mem_of_mem_erase h)),
      card_erase_add_one ha]
    exact hi.maximum J hj.isIndepSet
  exact ⟨b, miss, adj, eq.symm ▸ hj⟩

/-- For any subfamily of positions, the corresponding new vertices are distinct. -/
lemma spares (ex : Exchange G) {I D : Finset V} (hi : G.IsMaximumIndepSet I) (sub : D ⊆ I) :
    ∃ R : Finset V, R.card = D.card ∧ Disjoint R I ∧
      ∀ b ∈ R, ∃ a ∈ D, G.IsMaximumIndepSet (insert b (I.erase a)) := by
  classical
  have choices : ∀ a : V, ∃ b : V, a ∈ D →
      b ∉ I ∧ G.Adj a b ∧ G.IsMaximumIndepSet (insert b (I.erase a)) := by
    intro a
    by_cases ha : a ∈ D
    · obtain ⟨b, h⟩ := replaceOne ex hi (sub ha)
      exact ⟨b, fun _ => h⟩
    · exact ⟨a, fun h => False.elim (ha h)⟩
  choose f hf using choices
  have inj : Set.InjOn f D := by
    intro a ha c hc eq
    by_contra ne
    have h := (hf a ha).2.2
    have hc' : c ∈ insert (f a) (I.erase a) :=
      mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ne, sub hc⟩)
    have adj : G.Adj c (f a) := eq.symm ▸ (hf c hc).2.1
    exact noEdge h.isIndepSet hc' (mem_insert_self ..) adj
  refine ⟨D.image f, card_image_of_injOn inj, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact (hf a ha).1
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact ⟨a, ha, (hf a ha).2.2⟩

def Bad (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsIndepSet S ∧ ¬ ∃ I, G.IsMaximumIndepSet I ∧ S ⊆ I

structure Hole (G : SimpleGraph V) (S : Finset V) : Prop where
  bad : Bad G S
  fits : ∀ x ∈ S, ∃ I, G.IsMaximumIndepSet I ∧ S.erase x ⊆ I

lemma obstruction (h : ¬ WellCovered G) : ∃ S, Hole G S := by
  classical
  unfold WellCovered at h
  push Not at h
  obtain ⟨W, hW, fail⟩ := h
  have bad : Bad G W := by
    refine ⟨hW.1, ?_⟩
    rintro ⟨I, hi, sub⟩
    have eq := Subset.antisymm sub (coe_subset.mp (hW.2 hi.isIndepSet (coe_subset.mpr sub)))
    exact fail (eq.symm ▸ hi)
  let B := (univ : Finset (Finset V)).filter (Bad G)
  obtain ⟨S, hS, minimal⟩ := exists_min_image B card
    ⟨W, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  have b := (mem_filter.mp hS).2
  refine ⟨S, b, fun x hx => ?_⟩
  by_contra no
  have bad' : Bad G (S.erase x) := ⟨indepMono b.1 (erase_subset _ _), no⟩
  exact (not_lt_of_ge (minimal _ (mem_filter.mpr ⟨mem_univ _, bad'⟩)))
    (card_lt_card (erase_ssubset hx))

variable {S : Finset V}

lemma Hole.two (h : Hole G S) (cov : EmptyAntiCore G) : 2 ≤ S.card := by
  by_contra! small
  by_cases pos : S.Nonempty
  · obtain ⟨x, hx⟩ := pos
    obtain ⟨I, hi, hit⟩ := cov x
    exact h.bad.2 ⟨I, hi, fun z hz =>
      (card_le_one.mp (Nat.le_of_lt_succ small) x hx z hz) ▸ hit⟩
  · obtain ⟨I, hi⟩ := G.maximumIndepSet_exists
    exact h.bad.2 ⟨I, hi, fun z hz => False.elim (pos ⟨z, hz⟩)⟩

variable [DecidableRel G.Adj]

def priv (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : Finset V :=
  univ.filter fun b => G.Adj x b ∧ ∀ z ∈ S, z ≠ x → ¬ G.Adj z b

lemma Hole.four (h : Hole G S) (ex : Exchange G) {x : V} (hx : x ∈ S) :
    4 ≤ (priv G S x).card := by
  classical
  let T := S.erase x
  let C := univ.filter fun I : Finset V => G.IsMaximumIndepSet I ∧ T ⊆ I
  let N := fun I : Finset V => I.filter (G.Adj x)
  obtain ⟨I₀, h₀⟩ := h.fits x hx
  obtain ⟨I, hi, low⟩ := exists_min_image C (fun I => (N I).card)
    ⟨I₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  obtain ⟨maxi, sub⟩ := (mem_filter.mp hi).2
  have out : x ∉ I := fun hit => h.bad.2 ⟨I, maxi, by
    rw [← insert_erase hx]
    exact insert_subset hit sub⟩
  have keep : ∀ a ∈ N I, T ⊆ I.erase a := by
    intro a ha z hz
    apply mem_erase.mpr
    refine ⟨?_, sub hz⟩
    rintro rfl
    exact noEdge h.bad.1 hx (mem_of_mem_erase hz) (mem_filter.mp ha).2
  have two : 1 < (N I).card := by
    by_contra! small
    obtain ⟨a, ha, adj⟩ := hasEdge maxi out
    have hit : a ∈ N I := mem_filter.mpr ⟨ha, adj⟩
    have ind : G.IsIndepSet (↑(insert x (I.erase a) : Finset V) : Set V) := by
      apply indepInsert (indepMono maxi.isIndepSet (erase_subset _ _))
      intro b hb e
      exact (mem_erase.mp hb).1
        (card_le_one.mp small b (mem_filter.mpr ⟨mem_of_mem_erase hb, e⟩) a hit)
    have size : (insert x (I.erase a)).card = I.card := by
      rw [card_insert_of_notMem (fun e => out (mem_of_mem_erase e)), card_erase_add_one ha]
    refine h.bad.2 ⟨_, ⟨ind, fun K hk => (maxi.maximum K hk).trans_eq size.symm⟩, ?_⟩
    rw [← insert_erase hx]
    exact insert_subset_insert x (keep a hit)
  obtain ⟨R, size, dis, sp⟩ := spares ex maxi (show N I ⊆ I from filter_subset ..)
  have entry : ∀ K : Finset V, G.IsIndepSet K → T ⊆ K → N K ⊆ priv G S x := by
    intro K hk tk b hb
    obtain ⟨bk, xb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_univ _, xb, fun z hz ne =>
      noEdge hk (tk (mem_erase.mpr ⟨ne, hz⟩)) bk⟩
  have spareSub : R ⊆ priv G S x := by
    intro b hb
    obtain ⟨a, ha, hj⟩ := sp b hb
    let J := insert b (I.erase a)
    have tj : T ⊆ J := (keep a ha).trans (subset_insert ..)
    have adj : G.Adj x b := by
      by_contra no
      have lt : N J ⊂ N I := by
        refine ⟨?_, fun incl => ?_⟩
        · intro c hc
          obtain ⟨m, e⟩ := mem_filter.mp hc
          rcases mem_insert.mp m with rfl | cin
          · exact False.elim (no e)
          · exact mem_filter.mpr ⟨mem_of_mem_erase cin, e⟩
        · rcases mem_insert.mp (mem_filter.mp (incl ha)).1 with eq | m
          · exact no (eq ▸ (mem_filter.mp ha).2)
          · exact notMem_erase _ _ m
      exact (not_lt_of_ge (low J (mem_filter.mpr ⟨mem_univ _, hj, tj⟩))) (card_lt_card lt)
    exact entry J hj.isIndepSet tj (mem_filter.mpr ⟨mem_insert_self .., adj⟩)
  have le := card_le_card (union_subset spareSub (entry I maxi.isIndepSet sub))
  rw [card_union_of_disjoint (Disjoint.mono_right (filter_subset _ _) dis)] at le
  change R.card + (N I).card ≤ _ at le
  omega

lemma Hole.bound (h : Hole G S) (ex : Exchange G) {y : V} (hy : y ∈ S) :
    2 * G.indepNum + 3 * S.card ≤ Fintype.card V + 2 := by
  let T := S.erase y
  let P := T.biUnion (priv G S)
  have disj : (T : Set V).PairwiseDisjoint (priv G S) := by
    intro x hx z hz ne
    apply Finset.disjoint_left.mpr
    intro b bx bz
    exact (mem_filter.mp bx).2.2 z (mem_of_mem_erase hz) ne.symm (mem_filter.mp bz).2.1
  have four : T.card * 4 ≤ P.card := by
    unfold P
    rw [card_biUnion disj, ← sum_const_nat (s := T) (m := 4) (f := fun _ => 4)
      (fun _ _ => rfl)]
    exact sum_le_sum (fun x hx => h.four ex (mem_of_mem_erase hx))
  obtain ⟨I, hi, sub⟩ := h.fits y hy
  have ti : T ⊆ I := sub
  obtain ⟨R, size, dis, sp⟩ := spares ex hi (show I \ T ⊆ I from sdiff_subset)
  have avoids : ∀ K : Finset V, G.IsMaximumIndepSet K → T ⊆ K →
      Disjoint K (insert y P) := by
    intro K hk tk
    apply Finset.disjoint_left.mpr
    intro b hb hit
    rcases mem_insert.mp hit with rfl | m
    · apply h.bad.2
      refine ⟨K, hk, ?_⟩
      rw [← insert_erase hy]
      exact insert_subset hb tk
    · obtain ⟨x, hx, bx⟩ := mem_biUnion.mp m
      exact noEdge hk.isIndepSet (tk hx) hb (mem_filter.mp bx).2.1
  have dr : Disjoint R (insert y P) := by
    apply Finset.disjoint_left.mpr
    intro b hb
    obtain ⟨a, ha, hj⟩ := sp b hb
    have tj : T ⊆ insert b (I.erase a) := by
      intro z hz
      refine mem_insert_of_mem (mem_erase.mpr ⟨?_, ti hz⟩)
      rintro rfl
      exact (mem_sdiff.mp ha).2 hz
    exact Finset.disjoint_left.mp (avoids _ hj tj) (mem_insert_self ..)
  have out : y ∉ P := by
    intro hit
    obtain ⟨x, hx, yx⟩ := mem_biUnion.mp hit
    exact noEdge h.bad.1 (mem_of_mem_erase hx) hy (mem_filter.mp yx).2.1
  have le := card_le_univ ((R ∪ I) ∪ insert y P)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dr, avoids I hi ti⟩),
    card_insert_of_notMem out, card_union_of_disjoint dis] at le
  have ct : T.card + 1 = S.card := card_erase_add_one hy
  have ci := maxCard hi
  have ci' := card_sdiff_add_card_eq_card ti
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem lower (h : Counterexample G) :
    3 ≤ G.indepNum ∧ 2 * G.indepNum + 4 ≤ Fintype.card V := by
  classical
  obtain ⟨S, hs⟩ := obstruction h.2.2
  have two := hs.two h.1
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have lt : S.card < G.indepNum := by
    by_contra! ge
    exact hs.bad.2 ⟨S, ⟨hs.bad.1, fun _ ind => ind.card_le_indepNum.trans ge⟩, Subset.rfl⟩
  have bound := hs.bound (number_eq_iff_exchange.mp h.2.1) hy
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem atLeastTen (h : Counterexample G) : 10 ≤ Fintype.card V := by
  have := lower h
  omega

omit [DecidableEq V] in
theorem degreeLower (h : Counterexample G) : 4 ≤ G.maxDegree := by
  classical
  obtain ⟨S, hs⟩ := obstruction h.2.2
  have := hs.two h.1
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have sub : priv G S x ⊆ G.neighborFinset x :=
    fun b hb => (G.mem_neighborFinset x b).mpr (mem_filter.mp hb).2.1
  have le := (hs.four (number_eq_iff_exchange.mp h.2.1) hx).trans (card_le_card sub)
  rw [card_neighborFinset_eq_degree] at le
  exact le.trans (G.degree_le_maxDegree x)

omit [DecidableEq V] in
theorem subcubic (deg : G.maxDegree ≤ 3) (cov : EmptyAntiCore G)
    (eq : number G = G.indepNum) : WellCovered G := by
  by_contra no
  have := degreeLower (G := G) ⟨cov, eq, no⟩
  omega

end Forcing
