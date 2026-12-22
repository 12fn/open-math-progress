import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! The exceptional group in §3.1. The type α consists only of the leaves
of a common unrooted restriction. All group constraints are on that restriction. -/
namespace Hosts

variable {α β : Type}

/-- T x y z means the pair x,y is below the fork with z. -/
structure Triples (α : Type) where
  rel : α → α → α → Prop
  symm : ∀ {x y z}, rel x y z → rel y x z
  excl : ∀ {x y z}, rel x y z → ¬rel x z y
  chain : ∀ {x y w z}, x ≠ w → rel x y z → rel y w z → rel x w z

variable (T U : Triples α) (c : α → β)

def split (x y z w : α) : Prop :=
  (T.rel x y z ∧ T.rel x y w) ∨ (T.rel z w x ∧ T.rel z w y)

def Unrooted : Prop := ∀ x y z w : α,
  x ≠ y → z ≠ w → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
    (split T x y z w ↔ split U x y z w)

def Grafted : Prop := ∀ x y z : α,
  x ≠ y → c x = c y → c x ≠ c z → U.rel x y z

def Outside (i : β) (z : α) : Prop :=
  c z ≠ i ∧ ∀ x y, c x = i → c y = i → x ≠ y → T.rel x y z

def RootedOn (i : β) : Prop := ∀ x y z : α,
  c x = i → c y = i → c z = i → x ≠ y → x ≠ z → y ≠ z →
    (T.rel x y z ↔ U.rel x y z)

lemma resolve {x y z w : α} (p : T.rel x y w) (q : T.rel x z w) :
    split T x y z w ↔ T.rel x y z := by
  constructor
  · rintro (h|h)
    · exact h.1
    · exact (T.excl (T.symm q) h.1).elim
  · exact fun h => Or.inl ⟨h,p⟩

lemma sameRoot (e : Unrooted T U) (g : Grafted U c)
    {i : β} {w : α} (o : Outside T c i w) : RootedOn T U c i := by
  intro x y z hx hy hz xy xz yz
  have nw (a : α) (ha : c a = i) : a ≠ w := fun h => o.1 (h ▸ ha)
  have pu := g x y w xy (hx.trans hy.symm) (by rw [hx]; exact Ne.symm o.1)
  have qu := g x z w xz (hx.trans hz.symm) (by rw [hx]; exact Ne.symm o.1)
  rw [← resolve T (o.2 x y hx hy xy) (o.2 x z hx hz xz),
      ← resolve U pu qu]
  exact e x y z w xy (nw z hz) xz (nw x hx) yz (nw y hy)

theorem atMostOne (e : Unrooted T U) (g : Grafted U c)
    {i j : β} (ij : i ≠ j) (z : α) (hz : c z = j) :
    RootedOn T U c i ∨ RootedOn T U c j := by
  classical
  by_cases ok : ∀ x y, c x = i → c y = i → x ≠ y → T.rel x y z
  · exact Or.inl (sameRoot T U c e g (w := z) ⟨by rw [hz]; exact ij.symm, ok⟩)
  push Not at ok
  obtain ⟨x,y,hx,hy,xy,bad⟩ := ok
  have across (a b : α) (ha : c a = i) (hb : c b = j) : a ≠ b := by
    intro h
    exact ij (ha.symm.trans ((congrArg c h).trans hb))
  have star (w : α) (hw : c w = j) (zw : z ≠ w) : T.rel z w x := by
    have p : split U x y z w :=
      Or.inl ⟨g x y z xy (hx.trans hy.symm) (by rwa [hx,hz]),
              g x y w xy (hx.trans hy.symm) (by rwa [hx,hw])⟩
    rcases (e x y z w xy zw (across _ _ hx hz) (across _ _ hx hw)
      (across _ _ hy hz) (across _ _ hy hw)).mpr p with h|h
    · exact (bad h.1).elim
    · exact h.1
  right
  apply sameRoot T U c e g (w := x)
  refine ⟨by rwa [hx], ?_⟩
  intro a b ha hb ab
  by_cases za : z = a
  · subst a; exact star b hb ab
  by_cases zb : z = b
  · subst b; exact T.symm (star a ha ab.symm)
  exact T.chain ab (T.symm (star a ha za)) (star b hb zb)

/-- The unrooted sum in (1). G enumerates the occupied groups and f counts
their selected leaves. A single group is allowed. -/
theorem unrootedSum (e : Unrooted T U) (g : Grafted U c)
    (G : Finset β) (f : β → ℕ) (ne : G.Nonempty)
    (hit : ∀ i ∈ G, ∃ z, c z = i) {r a m : ℕ} (sz : G.card ≤ m)
    (all : ∀ i ∈ G, f i ≤ a)
    (good : ∀ i ∈ G, RootedOn T U c i → f i ≤ r) :
    ∑ i ∈ G, f i ≤ a + (m - 1) * r := by
  classical
  obtain ⟨x, hx, top⟩ := G.exists_mem_eq_sup ne f
  have lim : ∀ y ∈ G.erase x, f y ≤ r := by
    intro y hy
    obtain ⟨yx, h⟩ := Finset.mem_erase.mp hy
    obtain ⟨z,hz⟩ := hit x hx
    rcases atMostOne T U c e g yx z hz with u|u
    · exact good y h u
    · have le : f y ≤ G.sup f := Finset.le_sup h
      exact le.trans (top.le.trans (good x hx u))
  rw [← Finset.sum_erase_add G f hx, Nat.add_comm]
  apply Nat.add_le_add (all _ hx)
  have h := (G.erase x).sum_le_card_nsmul f r lim
  rw [Finset.card_erase_of_mem hx] at h
  exact le_trans (show ∑ y ∈ G.erase x, f y ≤ (G.card - 1) * r from h) (Nat.mul_le_mul_right r (Nat.sub_le_sub_right sz 1))

#print axioms Hosts.unrootedSum
end Hosts
