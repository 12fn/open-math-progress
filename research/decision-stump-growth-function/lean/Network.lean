import OddCut
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp

open Finset SimpleGraph
namespace Stump

/-- Parameters for the routing graph. Ranks strictly above k have room for t paths. -/
structure Band where
  m : ℕ
  r : ℕ
  k : ℕ
  t : ℕ
  kr : k < r
  half : 2*r ≤ m
  even : Even t
  lower : m.choose k ≤ t
  upper : ∀ j, k < j → j ≤ r → t ≤ m.choose j

namespace Band
variable (p : Band)
abbrev X := Fin p.m
abbrev Low := {a : Finset p.X // a.card = p.k}
abbrev High := {a : Finset p.X // p.k < a.card ∧ a.card ≤ p.r}
abbrev Start := Fin (p.t - p.m.choose p.k) ⊕ p.Low
abbrev Out := p.Start ⊕ p.High
abbrev V := p.Out ⊕ p.High

lemma nstart : Fintype.card p.Start = p.t := by
  simp [Start, Low, X, Fintype.card_finset_len, Nat.sub_add_cancel p.lower]

def label : p.Out → Finset p.X
  | .inl (.inl _) => ∅
  | .inl (.inr a) => a.val
  | .inr a => a.val

def rank : p.Out → ℕ
  | .inl _ => p.k
  | .inr a => a.val.card

lemma bounds (o : p.Out) : p.k ≤ p.rank o ∧ p.rank o ≤ p.r ∧
    (p.label o).card ≤ p.rank o := by
  rcases o with (d|a)|a
  · simp [rank, label, p.kr.le]
  · simp [rank, label, p.kr.le, a.property]
  · exact ⟨a.property.1.le, a.property.2, le_rfl⟩

lemma top_label (o : p.Out) (h : p.rank o = p.r) : (p.label o).card = p.r := by
  cases o
  · exact (p.kr.ne h).elim
  · exact h

def step (o : p.Out) (a : p.High) : Prop :=
  a.val.card = p.rank o + 1 ∧ p.label o ⊆ a.val

def pair (o q : p.Out) : Prop :=
  p.rank o = p.r ∧ p.rank q = p.r ∧ Disjoint (p.label o) (p.label q)

lemma pair_flip (o q : p.Out) : p.pair o q ↔ p.pair q o :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩, fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

def link : p.V → p.V → Prop
  | .inl o, .inl q => p.pair o q
  | .inl o, .inr a | .inr a, .inl o => p.step o a ∨ o = .inr a
  | .inr _, .inr _ => False

def graph : SimpleGraph p.V where
  Adj := p.link
  symm := ⟨by
    rintro (o|a) (q|b) <;> simp only [link] <;> try exact id
    exact (p.pair_flip _ _).mp⟩
  loopless := ⟨by
    rintro (o|a) h
    · change p.pair o o at h
      have e := p.top_label o h.1
      have nn : (p.label o).Nonempty := card_pos.mp (e.symm ▸ Nat.zero_lt_of_lt p.kr)
      obtain ⟨x,hx⟩ := nn
      exact disjoint_left.mp h.2.2 hx hx
    · exact h⟩

abbrev Perm := Equiv.Perm p.X
def rotL (e : p.Perm) : Equiv.Perm p.Low :=
  e.finsetCongr.subtypeEquiv (by intro a; simp)
def rotH (e : p.Perm) : Equiv.Perm p.High :=
  e.finsetCongr.subtypeEquiv (by intro a; simp)
def rotO (e : p.Perm) : Equiv.Perm p.Out :=
  ((Equiv.refl _).sumCongr (p.rotL e)).sumCongr (p.rotH e)
def rot (e : p.Perm) : Equiv.Perm p.V := (p.rotO e).sumCongr (p.rotH e)

@[simp] lemma high_rot (e : p.Perm) (a : p.High) :
    (p.rotH e a).val = a.val.map e.toEmbedding := rfl

@[simp] lemma rank_rot (e : p.Perm) (o : p.Out) : p.rank (p.rotO e o) = p.rank o := by
  cases o with
  | inl => rfl
  | inr a => exact card_map e.toEmbedding

@[simp] lemma label_rot (e : p.Perm) (o : p.Out) :
    p.label (p.rotO e o) = (p.label o).map e.toEmbedding := by
  rcases o with (d|a)|a
  · exact (map_empty _).symm
  · rfl
  · rfl

@[simp] lemma step_rot (e : p.Perm) (o : p.Out) (a : p.High) :
    p.step (p.rotO e o) (p.rotH e a) ↔ p.step o a := by simp [step]

@[simp] lemma pair_rot (e : p.Perm) (o q : p.Out) :
    p.pair (p.rotO e o) (p.rotO e q) ↔ p.pair o q := by simp [pair, disjoint_map]

def tag : p.V → Finset p.X
  | .inl o => p.label o
  | .inr a => a.val

lemma same_swap (a b : p.X) (v : p.V) (h : a ∈ p.tag v ↔ b ∈ p.tag v) :
    p.rot (Equiv.swap a b) v = v := by
  have eq : (p.tag v).map (Equiv.swap a b).toEmbedding = p.tag v := by
    ext i
    rw [mem_map_equiv, Equiv.symm_swap]
    by_cases ha : i = a
    · simpa [ha] using h.symm
    by_cases hb : i = b
    · simpa [hb] using h
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rcases v with ((d|l)|u)|u
  · rfl
  · exact congrArg (fun z : p.Low => Sum.inl (Sum.inl (Sum.inr z))) (Subtype.ext eq)
  · exact congrArg (fun z : p.High => Sum.inl (Sum.inr z)) (Subtype.ext eq)
  · exact congrArg Sum.inr (Subtype.ext eq : p.rotH (Equiv.swap a b) u = u)

lemma moved (a b : p.X) (A : Finset p.V)
    (h : Disjoint A (A.map (p.rot (Equiv.swap a b)).toEmbedding)) : Two p.graph A := by
  have sep : ∀ v ∈ A, ¬ (a ∈ p.tag v ↔ b ∈ p.tag v) :=
    fun v hv e => disjoint_left.mp h hv (mem_map.mpr ⟨v,hv,p.same_swap a b v e⟩)
  have cross : ∀ o : p.Out, ∀ u : p.High, Sum.inl o ∈ A → Sum.inr u ∈ A →
      p.step o u ∨ o = .inr u → (a ∈ p.label o ↔ a ∈ u.val) := by
    intro o u ho hu l
    rcases l with l|rfl
    · have h₁ := sep _ ho
      have h₂ := sep _ hu
      simp only [tag] at h₁ h₂
      have hm : b ∈ p.label o → b ∈ u.val := fun hb => l.2 hb
      exact ⟨fun ha => l.2 ha, by tauto⟩
    · rfl
  refine ⟨Sum.elim (fun o => a ∈ p.label o) (fun u => a ∉ u.val), ?_⟩
  rintro (o|u) hx (q|v) hy l
  · change p.pair o q at l
    have h₁ := sep _ hx
    have h₂ := sep _ hy
    have ha : a ∈ p.label o → a ∈ p.label q → False := fun ha => disjoint_left.mp l.2.2 ha
    have hb : b ∈ p.label o → b ∈ p.label q → False := fun hb => disjoint_left.mp l.2.2 hb
    simp only [tag, Sum.elim_inl] at *
    tauto
  · have := cross o v hx hy l
    simp only [Sum.elim_inl, Sum.elim_inr]
    tauto
  · have := cross q u hy hx l
    simp only [Sum.elim_inl, Sum.elim_inr]
    tauto
  · exact False.elim l

lemma noTop (A : Finset p.V) (h : ∀ o, Sum.inl o ∈ A → p.rank o ≠ p.r) : Two p.graph A := by
  refine ⟨Sum.elim (fun _ => True) (fun _ => False), ?_⟩
  rintro (o|u) hx (q|v) hy l
  · exact (h _ hx (show p.pair o q from l).1).elim
  · simp
  · simp
  · exact False.elim l

lemma fixed (A : Finset p.V)
    (h : ∀ a b, A.map (p.rot (Equiv.swap a b)).toEmbedding = A) :
    Two p.graph A ∨ Two p.graph Aᶜ := by
  by_cases nh : ∀ o, Sum.inl o ∈ A → p.rank o ≠ p.r
  · exact .inl (p.noTop _ nh)
  push Not at nh
  obtain ⟨o,ho,eo⟩ := nh
  rcases o with s|u
  · exact (p.kr.ne eo).elim
  right
  apply p.noTop
  rintro (s|v) hv ev
  · exact p.kr.ne ev
  have all : ∀ e : p.Perm, Sum.inl (Sum.inr (p.rotH e u)) ∈ A := by
    intro e
    induction e using Equiv.Perm.swap_induction_on with
    | one =>
      have e : p.rotH 1 u = u := Subtype.ext (by ext; rw [high_rot, mem_map_equiv]; rfl)
      rwa [e]
    | swap_mul e a b _ ih =>
      have f : p.rotH (Equiv.swap a b * e) u = p.rotH (Equiv.swap a b) (p.rotH e u) := by
        apply Subtype.ext
        simp only [high_rot, Finset.map_map]
        rfl
      rw [f, ← h a b]
      exact mem_map.mpr ⟨_,ih,rfl⟩
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq u.val v.val
    ((show u.val.card = p.r from eo).trans ev.symm)
  have eq : p.rotH e u = v := Subtype.ext he
  exact mem_compl.mp hv (eq ▸ all e)

end Band
end Stump
