import Bound
import Ten
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Sharpness at every permissible order and independence number. -/
open Finset SimpleGraph
namespace Forcing

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma notCovered {S : Finset V} (hs : Bad G S) : ¬ WellCovered G := by
  classical
  intro wc
  let C := univ.filter fun I : Finset V => G.IsIndepSet I ∧ S ⊆ I
  obtain ⟨I, hi, top⟩ := exists_max_image C card
    ⟨S, mem_filter.mpr ⟨mem_univ _, hs.1, Subset.rfl⟩⟩
  obtain ⟨ind, sub⟩ := (mem_filter.mp hi).2
  refine hs.2 ⟨I, wc I ⟨ind, ?_⟩, sub⟩
  intro T ht it
  have it' : I ⊆ T.toFinset := by simpa using it
  have good : G.IsIndepSet T.toFinset := by simpa
  have le := top _ (mem_filter.mpr ⟨mem_univ _, good, sub.trans it'⟩)
  exact Set.toFinset_subset.mp (eq_of_subset_of_card_le it' le).ge

section Sum

omit [Fintype V] [Fintype W] in
lemma indSum {I : Finset V} {J : Finset W} :
    (G ⊕g H).IsIndepSet (I.disjSum J) ↔ G.IsIndepSet I ∧ H.IsIndepSet J := by
  constructor
  · intro h
    constructor
    · apply G.isIndepSet_iff.mpr
      intro a ha b hb ne
      exact noEdge h (inl_mem_disjSum.mpr ha) (inl_mem_disjSum.mpr hb)
    · apply H.isIndepSet_iff.mpr
      intro a ha b hb ne
      exact noEdge h (inr_mem_disjSum.mpr ha) (inr_mem_disjSum.mpr hb)
  · rintro ⟨hi, hj⟩
    apply (G ⊕g H).isIndepSet_iff.mpr
    rintro (x|x) hx (y|y) hy _ e
    · exact noEdge hi (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy) e
    · simp at e
    · simp at e
    · exact noEdge hj (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy) e

lemma maxSum {I : Finset V} {J : Finset W} :
    (G ⊕g H).IsMaximumIndepSet (I.disjSum J) ↔
      G.IsMaximumIndepSet I ∧ H.IsMaximumIndepSet J := by
  constructor
  · intro h
    obtain ⟨hi, hj⟩ := indSum.mp h.isIndepSet
    refine ⟨⟨hi, fun K hk => ?_⟩, ⟨hj, fun K hk => ?_⟩⟩
    · have le := h.maximum _ (indSum.mpr ⟨hk, hj⟩)
      simpa using le
    · have le := h.maximum _ (indSum.mpr ⟨hi, hk⟩)
      simpa using le
  · rintro ⟨hi, hj⟩
    refine ⟨indSum.mpr ⟨hi.isIndepSet, hj.isIndepSet⟩, ?_⟩
    intro K hk
    obtain ⟨hl, hr⟩ := indSum.mp
      (show (G ⊕g H).IsIndepSet (K.toLeft.disjSum K.toRight) by simpa only [toLeft_disjSum_toRight])
    rw [card_disjSum, ← card_toLeft_add_card_toRight]
    exact Nat.add_le_add (hi.maximum _ hl) (hj.maximum _ hr)

lemma sumAlpha (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  obtain ⟨I, hi⟩ := G.maximumIndepSet_exists
  obtain ⟨J, hj⟩ := H.maximumIndepSet_exists
  rw [← maxCard (maxSum.mpr ⟨hi, hj⟩), card_disjSum, maxCard hi, maxCard hj]

lemma sumCounter (h : Counterexample G) (cov : EmptyAntiCore H) (ex : Exchange H) :
    Counterexample (G ⊕g H) := by
  classical
  obtain ⟨I, hi⟩ := G.maximumIndepSet_exists
  obtain ⟨J, hj⟩ := H.maximumIndepSet_exists
  refine ⟨?_, number_eq_iff_exchange.mpr ?_, ?_⟩
  · rintro (x|x)
    · obtain ⟨A, ha, hx⟩ := h.1 x
      exact ⟨_, maxSum.mpr ⟨ha, hj⟩, inl_mem_disjSum.mpr hx⟩
    · obtain ⟨B, hb, hx⟩ := cov x
      exact ⟨_, maxSum.mpr ⟨hi, hb⟩, inr_mem_disjSum.mpr hx⟩
  · intro K hk
    obtain ⟨hl, hr⟩ := maxSum.mp
      (show (G ⊕g H).IsMaximumIndepSet (K.toLeft.disjSum K.toRight) by simpa only [toLeft_disjSum_toRight])
    rintro (x|x) hx
    · obtain ⟨A, ha, keep, out⟩ :=
        number_eq_iff_exchange.mp h.2.1 _ hl x (mem_toLeft.mpr hx)
      refine ⟨_, maxSum.mpr ⟨ha, hr⟩, ?_, fun h' => out (inl_mem_disjSum.mp h')⟩
      rintro (z|z) hz ne
      · exact inl_mem_disjSum.mpr (keep z (mem_toLeft.mpr hz) (fun e => ne (congrArg _ e)))
      · exact inr_mem_disjSum.mpr (mem_toRight.mpr hz)
    · obtain ⟨B, hb, keep, out⟩ := ex _ hr x (mem_toRight.mpr hx)
      refine ⟨_, maxSum.mpr ⟨hl, hb⟩, ?_, fun h' => out (inr_mem_disjSum.mp h')⟩
      rintro (z|z) hz ne
      · exact inl_mem_disjSum.mpr (mem_toLeft.mpr hz)
      · exact inr_mem_disjSum.mpr (keep z (mem_toRight.mpr hz) (fun e => ne (congrArg _ e)))
  · obtain ⟨S, hs⟩ := obstruction h.2.2
    refine notCovered (S := S.disjSum J) ⟨indSum.mpr ⟨hs.bad.1, hj.isIndepSet⟩, ?_⟩
    rintro ⟨K, hk, sub⟩
    have split := maxSum.mp
      (show (G ⊕g H).IsMaximumIndepSet (K.toLeft.disjSum K.toRight) by simpa only [toLeft_disjSum_toRight])
    exact hs.bad.2 ⟨_, split.1, (disjSum_subset.mp sub).1⟩

def edge : SimpleGraph Bool := ⊤

lemma single (x : Bool) : edge.IsMaximumIndepSet {x} := by
  refine ⟨by simp [isIndepSet_iff], fun t ht => ?_⟩
  rw [card_singleton]
  exact card_le_one.mpr (fun a ha b hb => by
    by_contra ne
    exact noEdge ht ha hb ((top_adj ..).mpr ne))

lemma edgeAlpha : edge.indepNum = 1 := (maxCard (single true)).symm.trans (card_singleton _)

lemma addEdge (h : Counterexample G) : Counterexample (G ⊕g edge) := by
  refine sumCounter h (fun x => ⟨_, single x, mem_singleton_self _⟩) ?_
  intro I hi x hx
  have size := maxCard hi
  rw [edgeAlpha] at size
  exact ⟨_, single (!x), fun z hz ne => False.elim
    (ne (card_le_one.mp size.le z hz x hx)), by cases x <;> decide +kernel⟩

end Sum

section Blowup

/-- Each fiber of p is a clique. Edges between fibers follow the original graph. -/
def expand (G : SimpleGraph V) (p : W → V) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (p x = p y ∨ G.Adj (p x) (p y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {p : W → V} [DecidableEq V] [DecidableEq W]

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma project {I : Finset W} (h : (expand G p).IsIndepSet I) :
    G.IsIndepSet (I.image p) ∧ (I.image p).card = I.card := by
  constructor
  · apply G.isIndepSet_iff.mpr
    intro x hx y hy ne adj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact noEdge h ha hb ⟨fun eq => ne (congrArg p eq), Or.inr adj⟩
  · apply card_image_of_injOn
    intro a ha b hb eq
    by_contra ne
    exact noEdge h ha hb ⟨ne, Or.inl eq⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma sectionThrough (hp : Function.Surjective p) {I : Finset W}
    (ind : (expand G p).IsIndepSet I) :
    ∃ s : V → W, Function.RightInverse s p ∧ ∀ w ∈ I, s (p w) = w := by
  classical
  have localChoice : ∀ v, ∃ w, p w = v ∧ ∀ z ∈ I, p z = v → w = z := by
    intro v
    by_cases hit : ∃ z ∈ I, p z = v
    · obtain ⟨w, hw, eq⟩ := hit
      refine ⟨w, eq, fun z hz he => ?_⟩
      by_contra ne
      exact noEdge ind hw hz ⟨ne, Or.inl (eq.trans he.symm)⟩
    · obtain ⟨w, hw⟩ := hp v
      exact ⟨w, hw, fun z hz he => False.elim (hit ⟨z, hz, he⟩)⟩
  choose s hs using localChoice
  exact ⟨s, fun v => (hs v).1, fun w hw => (hs _).2 w hw rfl⟩

omit [Fintype V] [Fintype W] [DecidableEq V] in
lemma liftInd {s : V → W} (hs : Function.RightInverse s p)
    {I : Finset V} (hi : G.IsIndepSet I) : (expand G p).IsIndepSet (I.image s) := by
  apply (expand G p).isIndepSet_iff.mpr
  intro x hx y hy ne adj
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  have bad := adj.2
  rw [hs a, hs b] at bad
  exact bad.elim (fun e => ne (congrArg s e)) (noEdge hi ha hb)

lemma liftMax {s : V → W} (hs : Function.RightInverse s p)
    {I : Finset V} (hi : G.IsMaximumIndepSet I) :
    (expand G p).IsMaximumIndepSet (I.image s) := by
  refine ⟨liftInd hs hi.isIndepSet, fun K hk => ?_⟩
  obtain ⟨ind, eq⟩ := project hk
  rw [card_image_of_injective _ hs.injective, ← eq]
  exact hi.maximum _ ind

lemma expandAlpha (G : SimpleGraph V) (hp : Function.Surjective p) :
    (expand G p).indepNum = G.indepNum := by
  obtain ⟨I, hi⟩ := G.maximumIndepSet_exists
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  rw [← maxCard (liftMax hs hi), card_image_of_injective _ hs.injective, maxCard hi]

lemma projectMax (hp : Function.Surjective p) {I : Finset W}
    (hi : (expand G p).IsMaximumIndepSet I) : G.IsMaximumIndepSet (I.image p) := by
  obtain ⟨ind, eq⟩ := project hi.isIndepSet
  rw [maxCard hi, expandAlpha G hp] at eq
  exact ⟨ind, fun _ h => h.card_le_indepNum.trans_eq eq.symm⟩

lemma expandCounter (hp : Function.Surjective p) (h : Counterexample G) :
    Counterexample (expand G p) := by
  refine ⟨?_, number_eq_iff_exchange.mpr ?_, ?_⟩
  · intro w
    obtain ⟨I, hi, hit⟩ := h.1 (p w)
    obtain ⟨s, hs, fix⟩ := sectionThrough hp (G := G) (I := {w})
      (by simp [isIndepSet_iff])
    exact ⟨_, liftMax hs hi, mem_image.mpr ⟨_, hit, fix w (mem_singleton_self _)⟩⟩
  · intro I hi x hx
    obtain ⟨s, hs, fix⟩ := sectionThrough hp hi.isIndepSet
    obtain ⟨J, hj, keep, out⟩ := number_eq_iff_exchange.mp h.2.1 _ (projectMax hp hi)
      (p x) (mem_image_of_mem p hx)
    refine ⟨_, liftMax hs hj, ?_, ?_⟩
    · intro z hz ne
      have dne : p z ≠ p x := fun eq =>
        ne ((fix z hz).symm.trans ((congrArg s eq).trans (fix x hx)))
      exact mem_image.mpr ⟨_, keep _ (mem_image_of_mem p hz) dne, fix z hz⟩
    · intro hit
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hit
      exact out ((hs a).symm ▸ ha)
  · obtain ⟨S, bad⟩ := obstruction h.2.2
    obtain ⟨s, hs⟩ := hp.hasRightInverse
    refine notCovered (S := S.image s) ⟨liftInd hs bad.bad.1, ?_⟩
    rintro ⟨I, hi, sub⟩
    exact bad.bad.2 ⟨_, projectMax hp hi, fun x hx =>
      mem_image.mpr ⟨_, sub (mem_image_of_mem s hx), hs x⟩⟩

end Blowup

def Realized (n k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Counterexample G ∧ Fintype.card V = n ∧ G.indepNum = k

lemma baseCase (d : ℕ) : Realized (10 + d) 3 := by
  let p : Ten.V ⊕ Fin d → Ten.V := Sum.elim id (fun _ => 0)
  have hp : Function.Surjective p := fun x => ⟨Sum.inl x, rfl⟩
  refine ⟨_, inferInstance, _, expandCounter hp Ten.counter, ?_,
    (expandAlpha _ hp).trans Ten.alpha⟩
  simp [Ten.V]

lemma step {n k : ℕ} (h : Realized n k) : Realized (n + 2) (k + 1) := by
  obtain ⟨V, fv, G, bad, size, alpha⟩ := h
  exact ⟨_, inferInstance, _, addEdge bad, by rw [Fintype.card_sum, Fintype.card_bool, size],
    by rw [sumAlpha, edgeAlpha, alpha]⟩

theorem spectrum (n k : ℕ) : Realized n k ↔ 3 ≤ k ∧ 2 * k + 4 ≤ n := by
  constructor
  · rintro ⟨V, fv, G, h, rfl, rfl⟩
    exact lower h
  · rintro ⟨hk, hn⟩
    have family (r d : ℕ) : Realized (10 + d + 2 * r) (3 + r) := by
      induction r with
      | zero => simpa using baseCase d
      | succ r ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact step ih
    convert family (k - 3) (n - (2 * k + 4)) using 1 <;> omega

end Forcing
