import Game
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
open Finset
namespace Indicated
abbrev Idx (q : ℕ) := Option (Fin q × Option (Fin q))

variable {q : ℕ}
def onBoard : Idx q → Idx q → Bool
  | none, none => true
  | none, some (_, b) => b.isNone
  | some (_, y), none => y.isNone
  | some (_, none), some (_, none) => false
  | some (i, none), some (s, some _) => i.val == s.val
  | some (i, some _), some (x, none) => i.val == x.val
  | some (x, some y), some (s, some b) => y.val == (s.val*x.val+b.val)%q

lemma card_idx : Fintype.card (Idx q) = v q := by
  simp [Idx,v]
  ring

namespace Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (D : Plane A B q)

structure Chart where
  p : Idx q → A
  l : Idx q → B
  bp : Function.Bijective p
  bl : Function.Bijective l
  rel : ∀ i j, p i ∈ D.line (l j) ↔ onBoard i j = true

lemma onepoint {l m : B} (hne : l ≠ m) {a b : A}
    (ha : a ∈ D.line l) (ha' : a ∈ D.line m)
    (hb : b ∈ D.line l) (hb' : b ∈ D.line m) : a = b :=
  card_le_one.mp (D.meet l m hne).le a (mem_inter.mpr ⟨ha,ha'⟩)
    b (mem_inter.mpr ⟨hb,hb'⟩)

lemma meet_exists {l m : B} (hne : l ≠ m) : ∃ a, a ∈ D.line l ∧ a ∈ D.line m := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < (D.line l ∩ D.line m).card by rw [D.meet l m hne]; decide)
  exact ⟨a,mem_inter.mp h⟩

lemma pencil (T : B) (p : A) (hp : p ∈ D.line T) :
    ∃ f : Fin q → B, Function.Injective f ∧ ∀ i, p ∈ D.line (f i) ∧ f i ≠ T := by
  have sz : Fintype.card ((D.star p).erase T) = q := by
    rw [Fintype.card_coe, card_erase_of_mem ((D.inc p T).mpr hp), D.through]
    omega
  let e := (Fintype.equivFinOfCardEq sz).symm
  refine ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i
  obtain ⟨h1,h2⟩ := mem_erase.mp (e i).property
  exact ⟨(D.inc _ _).mp h2,h1⟩

structure Grid where
  T : B
  V : A
  H : A
  C : Fin q → B
  R : Fin q → B
  P : Fin q → Fin q → A
  vT : V ∈ D.line T
  hT : H ∈ D.line T
  vh : V ≠ H
  vc : ∀ i, V ∈ D.line (C i)
  hr : ∀ i, H ∈ D.line (R i)
  ct : ∀ i, C i ≠ T
  rt : ∀ i, R i ≠ T
  ci : Function.Injective C
  ri : Function.Injective R
  pc : ∀ x y, P x y ∈ D.line (C x)
  pr : ∀ x y, P x y ∈ D.line (R y)

lemma grid_exists (hq : 2 ≤ q) : Nonempty D.Grid := by
  obtain ⟨T,_⟩ := card_pos.mp (show 0 < (univ : Finset B).card by
    rw [card_univ,D.lines]; unfold v; omega)
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (D.line T).card by rw [D.onLine]; omega)
  obtain ⟨H,hh⟩ := card_pos.mp (show 0 < ((D.line T).erase V).card by
    rw [card_erase_of_mem hv, D.onLine]; omega)
  obtain ⟨hne,hh⟩ := mem_erase.mp hh
  obtain ⟨C,ci,c⟩ := D.pencil T V hv
  obtain ⟨R,ri,r⟩ := D.pencil T H hh
  have cr (x y : Fin q) : C x ≠ R y := by
    intro e
    exact hne (D.onepoint (c x).2 (by rw [e]; exact (r y).1) hh (c x).1 hv)
  choose P pc pr using fun x y => D.meet_exists (cr x y)
  exact ⟨⟨T,V,H,C,R,P,hv,hh,hne.symm,fun i => (c i).1,fun i => (r i).1,
    fun i => (c i).2,fun i => (r i).2,ci,ri,pc,pr⟩⟩

namespace Grid
variable {D} (G : D.Grid)
lemma off (x y : Fin q) : G.P x y ∉ D.line G.T := by
  intro h
  exact G.vh ((D.onepoint (G.ct x) (G.vc x) G.vT (G.pc x y) h).trans
    (D.onepoint (G.rt y) (G.pr x y) h (G.hr y) G.hT))

lemma col (x y z : Fin q) : G.P x y ∈ D.line (G.C z) ↔ x = z := by
  refine ⟨fun h => ?_, fun e => e ▸ G.pc x y⟩
  by_contra he
  have h' := D.onepoint (G.ci.ne he) (G.pc x y) h (G.vc x) (G.vc z)
  exact G.off x y (h' ▸ G.vT)

lemma row (x y z : Fin q) : G.P x y ∈ D.line (G.R z) ↔ y = z := by
  refine ⟨fun h => ?_, fun e => e ▸ G.pr x y⟩
  by_contra he
  have h' := D.onepoint (G.ri.ne he) (G.pr x y) h (G.hr y) (G.hr z)
  exact G.off x y (h' ▸ G.hT)

lemma fill (x : Fin q) {a : A} (ha : a ∈ D.line (G.C x)) (hn : a ∉ D.line G.T) :
    ∃ y, G.P x y = a := by
  have sub : (univ.image (G.P x)) ⊆ (D.line (G.C x)).erase G.V := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact mem_erase.mpr ⟨fun e => G.off x y (e ▸ G.vT),G.pc x y⟩
  have inj : Function.Injective (G.P x) := by
    intro y z h
    exact (G.row x y z).mp (by rw [h]; exact G.pr x z)
  have he := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (G.vc x), D.onLine,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega)
  have h : a ∈ univ.image (G.P x) := by
    rw [he]
    exact mem_erase.mpr ⟨fun e => hn (e ▸ G.vT),ha⟩
  simpa using h

end Grid
end Plane
end Indicated
