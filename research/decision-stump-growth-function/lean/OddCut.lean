import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A fractional matching criterion by uncrossing odd cuts. -/
open Finset SimpleGraph
namespace Stump

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure Weights (G : SimpleGraph V) where
  w : V → V → ℚ
  sym : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y
  supp : ∀ x y, w x y ≠ 0 → G.Adj x y
  deg : ∀ x, ∑ y, w x y = 1

def Two (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ p : V → Prop, ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ¬ (p x ↔ p y)

namespace Weights
variable (f : Weights G)

def mass (A B : Finset V) : ℚ := ∑ x ∈ A, ∑ y ∈ B, f.w x y
def cut (A : Finset V) : ℚ := f.mass A Aᶜ

omit [DecidableEq V] in
lemma flip (A B : Finset V) : f.mass A B = f.mass B A := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => f.sym x y

omit [DecidableEq V] in
lemma full (A : Finset V) : f.mass A univ = A.card := by simp [mass, f.deg]
omit [DecidableEq V] in
lemma mono {A B C : Finset V} (h : A ⊆ B) : f.mass A C ≤ f.mass B C :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => sum_nonneg fun y _ => f.nonneg x y

lemma compl (A : Finset V) : f.cut Aᶜ = f.cut A := by
  rw [cut, compl_compl, flip, cut]

lemma split (A B : Finset V) : f.mass A B + f.mass A Bᶜ = A.card := by
  rw [← f.full A]
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_add_sum_compl B _

lemma bip_bound {A L R : Finset V} (hl : L ⊆ A) (hr : R ⊆ A)
    (sep : ∀ x ∈ L, ∀ y ∈ A, G.Adj x y → y ∈ R) :
    (L.card : ℚ) ≤ R.card + f.cut A := by
  have h : f.mass L R = f.mass L A := by
    apply sum_congr rfl
    exact fun x hx => sum_subset hr fun y hy hn => by
      by_contra h
      exact hn (sep x hx y hy (f.supp _ _ h))
  rw [← f.split L A, ← h, f.flip L R, ← f.full R]
  exact add_le_add (by rw [f.flip R L, f.flip R univ]; exact f.mono (subset_univ _))
    (f.mono hl)

lemma bip {A : Finset V} (odd : Odd A.card) (b : Two G A) : 1 ≤ f.cut A := by
  classical
  obtain ⟨p, hp⟩ := b
  let L := A.filter p
  let R := A.filter fun x => ¬ p x
  have l : L ⊆ A := filter_subset _ _
  have r : R ⊆ A := filter_subset _ _
  have h₁ := f.bip_bound l r fun x hx y hy e =>
    mem_filter.mpr ⟨hy, fun h => hp x (l hx) y hy e (iff_of_true (mem_filter.mp hx).2 h)⟩
  have h₂ := f.bip_bound r l fun x hx y hy e =>
    mem_filter.mpr ⟨hy, by
      by_contra h
      exact hp x (r hx) y hy e (iff_of_false (mem_filter.mp hx).2 h)⟩
  have hh : L.card + R.card = A.card := card_filter_add_card_filter_not p
  rw [Nat.odd_iff] at odd
  rcases show L.card+1 ≤ R.card ∨ R.card+1 ≤ L.card by omega with a|a
  · have h : (L.card : ℚ)+1 ≤ R.card := by exact_mod_cast a
    linarith
  · have h : (R.card : ℚ)+1 ≤ L.card := by exact_mod_cast a
    linarith

lemma delta (A : Finset V) : f.cut A =
    ∑ x, ∑ y, if x ∈ A ∧ y ∉ A then f.w x y else 0 := by
  simp_rw [ite_and] -- expand using two indicator functions
  simp [cut, mass]
  refine sum_congr rfl fun x _ => ?_
  have e : Aᶜ = univ.filter (fun x => x ∉ A) := by ext; simp
  rw [e, sum_filter]
  simp

lemma submod (A B : Finset V) :
    f.cut (A ∩ B) + f.cut (A ∪ B) ≤ f.cut A + f.cut B := by
  simp only [delta, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := f.nonneg x y
  by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;>
    by_cases ya : y ∈ A <;> by_cases yb : y ∈ B <;> simp [*]

lemma diffmod (A B : Finset V) :
    f.cut (A \ B) + f.cut (B \ A) ≤ f.cut A + f.cut B := by
  have h := f.submod A Bᶜ
  have h₁ : A ∩ Bᶜ = A \ B := by ext; simp
  have h₂ : A ∪ Bᶜ = (B \ A)ᶜ := by ext; simp; tauto
  rwa [h₁, h₂, f.compl, f.compl] at h

lemma invariant (A : Finset V) (e : Equiv.Perm V)
    (h : ∀ x y, f.w (e x) (e y) = f.w x y) : f.cut (A.map e.toEmbedding) = f.cut A := by
  rw [f.delta, f.delta]
  symm
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  simp [h]

lemma odd_cuts {I : Type*} (e : I → Equiv.Perm V)
    (pres : ∀ i x y, f.w (e i x) (e i y) = f.w x y)
    (moved : ∀ i A, Disjoint A (A.map (e i).toEmbedding) → Two G A)
    (fixed : ∀ A, (∀ i, A.map (e i).toEmbedding = A) → Two G A ∨ Two G Aᶜ)
    (even : Even (Fintype.card V)) (S : Finset V) (hs : Odd S.card) : 1 ≤ f.cut S := by
  classical
  let odd := univ.filter fun a : Finset V => Odd a.card
  have mem : ∀ a : Finset V, a ∈ odd ↔ Odd a.card := by simp [odd]
  obtain ⟨U, hu, minU⟩ := exists_min_image odd f.cut ⟨S, (mem S).2 hs⟩
  let best := odd.filter fun a => f.cut a = f.cut U
  obtain ⟨A, ha, minA⟩ := exists_min_image best Finset.card
    ⟨U, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hAo,hAu⟩ := mem_filter.mp ha
  have hA := (mem A).1 hAo
  have minimal : ∀ a : Finset V, Odd a.card → f.cut A ≤ f.cut a :=
    fun a h => hAu.trans_le (minU a ((mem a).2 h))
  have small : ∀ X Y : Finset V, Odd X.card → Odd Y.card →
      f.cut X + f.cut Y ≤ f.cut A + f.cut A → A.card ≤ X.card := by
    intro X Y hX hY h
    exact minA X (mem_filter.mpr ⟨(mem X).2 hX, by
      have := minimal X hX
      have := minimal Y hY
      linarith⟩)
  refine le_trans ?_ (minimal S hs)
  by_contra! bad
  have allfixed : ∀ i, A.map (e i).toEmbedding = A := by
    intro i
    let B := A.map (e i).toEmbedding
    have cb : B.card = A.card := card_map _
    have wb : f.cut B = f.cut A := f.invariant A (e i) (pres i)
    have ho := Nat.odd_iff.mp hA
    have hu := card_union_add_card_inter A B
    by_cases hi : Odd (A ∩ B).card
    · have sub := f.submod A B
      rw [wb] at sub
      have sz := small _ _ hi (by rw [Nat.odd_iff] at hi ⊢; omega : Odd (A ∪ B).card) sub
      exact (eq_of_subset_of_card_le inter_subset_right (cb.trans_le sz)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left sz)
    · have sub := f.diffmod A B
      rw [wb] at sub
      have u := card_sdiff_add_card_inter A B
      have v := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at v
      rw [Nat.odd_iff] at hi
      have sz := small (A \ B) (B \ A) (by rw [Nat.odd_iff]; omega)
        (by rw [Nat.odd_iff]; omega) sub
      have hd : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (by omega))
      exact False.elim (bad.not_ge (f.bip hA (moved i A hd)))
  rcases fixed A allfixed with h|h
  · exact bad.not_ge (f.bip hA h)
  · have hAc : Odd Aᶜ.card := by
      have := card_le_univ A
      rw [Nat.odd_iff] at hA
      rw [Nat.even_iff] at even
      rw [Nat.odd_iff, card_compl]
      omega
    exact bad.not_ge ((f.compl A) ▸ f.bip hAc h : 1 ≤ f.cut A)

lemma tutte_of_cuts (cuts : ∀ S : Finset V, Odd S.card → 1 ≤ f.cut S) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u
  let D := (⊤ : G.Subgraph).deleteVerts u
  let H := D.coe
  let cs := H.oddComponents.toFinset
  let E : D.verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let block := fun c : H.ConnectedComponent => c.supp.toFinset.map E
  have pair : (↑cs : Set H.ConnectedComponent).PairwiseDisjoint block := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, hab⟩ := mem_map.mp hy
    obtain rfl := E.injective hab
    exact hcd (((c.mem_supp_iff _).mp (Set.mem_toFinset.mp ha)).symm.trans
      ((d.mem_supp_iff _).mp (Set.mem_toFinset.mp hb)))
  have one : ∀ c ∈ cs, 1 ≤ f.mass (block c) u.toFinset := by
    intro c hc
    have hc' : c ∈ H.oddComponents := Set.mem_toFinset.mp hc
    have odd : Odd c.supp.ncard := hc'
    rw [Set.ncard_eq_toFinset_card'] at odd
    refine (cuts (block c) (by simpa [block] using odd)).trans ?_
    unfold cut mass
    refine sum_le_sum fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    refine le_trans (b := ∑ y ∈ ((block c)ᶜ ∩ u.toFinset), f.w (E a) y) ?_
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun y _ _ => f.nonneg _ y)
    apply le_of_eq
    symm
    refine sum_subset inter_subset_left fun y hy hn => ?_
    have ny : y ∉ u := fun h => hn (mem_inter.mpr ⟨hy, Set.mem_toFinset.mpr h⟩)
    by_contra h
    let b : D.verts := ⟨y, ⟨trivial, ny⟩⟩
    have adj : H.Adj a b := ⟨a.property, b.property, f.supp _ _ h⟩
    have hb : b ∈ c.supp := (c.mem_supp_iff _).mpr
      ((ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans
        ((c.mem_supp_iff _).mp (Set.mem_toFinset.mp ha)))
    exact (mem_compl.mp hy) (mem_map.mpr ⟨b, Set.mem_toFinset.mpr hb, rfl⟩)
  have bound : (cs.card : ℚ) ≤ u.toFinset.card := calc
    _ = ∑ _c ∈ cs, (1 : ℚ) := by simp
    _ ≤ ∑ c ∈ cs, f.mass (block c) u.toFinset := sum_le_sum one
    _ = f.mass (cs.biUnion block) u.toFinset := (sum_biUnion pair).symm
    _ ≤ f.mass univ u.toFinset := f.mono (subset_univ _)
    _ = _ := by rw [f.flip, f.full]
  change ¬ u.ncard < H.oddComponents.ncard
  rw [not_lt, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact_mod_cast bound

theorem perfect {I : Type*} (e : I → Equiv.Perm V)
    (pres : ∀ i x y, f.w (e i x) (e i y) = f.w x y)
    (moved : ∀ i A, Disjoint A (A.map (e i).toEmbedding) → Two G A)
    (fixed : ∀ A, (∀ i, A.map (e i).toEmbedding = A) → Two G A ∨ Two G Aᶜ)
    (even : Even (Fintype.card V)) : ∃ M : G.Subgraph, M.IsPerfectMatching :=
  f.tutte_of_cuts (f.odd_cuts e pres moved fixed even)

end Weights
end Stump
