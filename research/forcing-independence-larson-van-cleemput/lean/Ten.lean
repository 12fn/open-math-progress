import Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation

open Finset SimpleGraph
namespace Forcing
namespace Ten

abbrev V := Fin 10

/-- Indices of the six consecutive cliques (starting at zero). -/
def part : V → ℕ := ![0,0,1,2,2,3,3,4,5,5]
def edge (x y : V) : Prop :=
  x ≠ y ∧ part x ≤ part y + 1 ∧ part y ≤ part x + 1

instance : DecidableRel edge := fun x y => by unfold edge; infer_instance

def graph : SimpleGraph V where
  Adj := edge
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

/-- Join consecutive pairs of parts into three disjoint cliques. -/
def block : V → Fin 3 := ![0,0,0,1,1,1,1,2,2,2]

lemma blocks : ∀ x y, block x = block y → x ≠ y → graph.Adj x y := by
  decide +kernel

lemma upper {I : Finset V} (h : graph.IsIndepSet I) : I.card ≤ 3 := by
  have inj : Set.InjOn block I := fun x hx y hy he => by
    by_contra ne
    exact noEdge h hx hy (blocks x y he ne)
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin 3)

lemma covers : ∀ x : V, ∃ y z : V,
    graph.IsIndepSet (↑({x,y,z} : Finset V) : Set V) ∧
    ({x,y,z} : Finset V).card = 3 := by
  decide +kernel

lemma covered : EmptyAntiCore graph := by
  intro x
  obtain ⟨y, z, h, c⟩ := covers x
  exact ⟨{x,y,z}, ⟨h, fun _ hs => (upper hs).trans_eq c.symm⟩, by simp⟩

lemma alpha : graph.indepNum = 3 := by
  obtain ⟨y, z, h, c⟩ := covers 0
  exact (maxCard (G := graph) (I := {0,y,z})
    ⟨h, fun _ hs => (upper hs).trans_eq c.symm⟩).symm.trans c

/-- A second choice that works in every independent set containing x. -/
def alt : V → V := ![1,0,0,4,3,6,5,9,9,8]

lemma alternate : ∀ x, graph.Adj x (alt x) ∧
    ∀ z, x ≠ z → ¬ graph.Adj x z → ¬ graph.Adj (alt x) z := by
  decide +kernel

lemma swaps : Exchange graph := by
  intro I hI x hx
  obtain ⟨adj, compatible⟩ := alternate x
  have out : alt x ∉ I := fun hit => noEdge hI.isIndepSet hx hit adj
  let J := insert (alt x) (I.erase x)
  have ind : graph.IsIndepSet J := by
    apply indepInsert (indepMono hI.isIndepSet (erase_subset x I))
    intro z hz
    obtain ⟨ne, inz⟩ := mem_erase.mp hz
    exact compatible z ne.symm (noEdge hI.isIndepSet hx inz)
  have size : J.card = I.card := by
    unfold J
    rw [card_insert_of_notMem (fun h => out (mem_of_mem_erase h)),
      card_erase_of_mem hx]
    have := card_pos.mpr (show I.Nonempty from ⟨_, hx⟩)
    omega
  refine ⟨J, ⟨ind, fun t ht => (hI.maximum t ht).trans_eq size.symm⟩, ?_, ?_⟩
  · exact fun _ hz ne => mem_insert_of_mem (mem_erase.mpr ⟨ne, hz⟩)
  · simp [J, adj.ne]

def pair : Finset V := {2,7}

lemma blocked : Maximal graph.IsIndepSet (pair : Set V) := by
  have dom : ∀ x : V, x ∈ pair ∨ graph.Adj x 2 ∨ graph.Adj x 7 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro t ht sub x hx
  rcases dom x with hx' | a | a
  · exact hx'
  · exact False.elim (graph.isIndepSet_iff.mp ht hx (sub (by decide +kernel : (2 : V) ∈ pair)) a.ne a)
  · exact False.elim (graph.isIndepSet_iff.mp ht hx (sub (by decide +kernel : (7 : V) ∈ pair)) a.ne a)

theorem counter : Counterexample graph := by
  refine ⟨covered, number_eq_iff_exchange.mpr swaps, fun wc => ?_⟩
  have eq := maxCard (wc pair blocked)
  rw [alpha] at eq
  exact (by decide +kernel : pair.card ≠ 3) eq

theorem refutation :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      EmptyAntiCore G → number G = G.indepNum → WellCovered G) :=
  fun claim => counter.2.2 (claim V graph counter.1 counter.2.1)

theorem connected : graph.Connected := by
  have path : ∀ i : Fin 9, graph.Adj i.castSucc i.succ := by decide +kernel
  have reach : ∀ x, graph.Reachable 0 x :=
    Fin.induction (Reachable.refl _) (fun i ih => ih.trans (path i).reachable)
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem maxDegree : graph.maxDegree = 4 := by
  have deg : graph.degree 2 = 4 := by decide +kernel
  exact Nat.le_antisymm (graph.maxDegree_le_of_forall_degree_le 4 (by decide +kernel))
    (deg ▸ graph.degree_le_maxDegree 2)

end Ten
end Forcing
