import Network
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace Stump
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α]
def share (s : Finset α) (x : ℚ) (a : α) := if a ∈ s then x / s.card else 0

lemma share_sum (s : Finset α) (h : s.Nonempty) (x : ℚ) :
    ∑ a, share s x a = x := by
  have hp : (s.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp [share, hp, mul_div_cancel₀]

omit [Fintype α] in
lemma share_rot (s t : Finset α) (e : Equiv.Perm α) (h : ∀ a, e a ∈ t ↔ a ∈ s)
    (x : ℚ) (a : α) : share t x (e a) = share s x a := by
  have eq : s.map e.toEmbedding = t := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    simp [h]
  unfold share
  have ct : t.card = s.card := eq ▸ card_map _
  simp only [h, ct]

namespace Band
variable (p : Band)

def rate (j : ℕ) : ℚ := p.t / (p.m.choose j : ℚ)
def send : p.Out → ℚ
  | .inl _ => 1
  | .inr a => p.rate a.val.card

lemma rate_bounds (a : p.High) : 0 ≤ p.rate a.val.card ∧ p.rate a.val.card ≤ 1 := by
  have h := p.upper _ a.property.1 a.property.2
  have h₀ := p.half
  have h₁ := a.property.2
  have pos : (0 : ℚ) < p.m.choose a.val.card := by
    exact_mod_cast Nat.choose_pos (by omega : a.val.card ≤ p.m)
  unfold rate
  refine ⟨by positivity, (div_le_iff₀ pos).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast h

def nexts (o : p.Out) := univ.filter (p.step o)
def ends (o : p.Out) := univ.filter (p.pair o)
def up (o : p.Out) := share (p.nexts o) (p.send o)
def across (o : p.Out) := share (p.ends o) (p.send o)
def unused (o : p.Out) (a : p.High) :=
  if o = .inr a then 1 - p.rate a.val.card else 0

def weight : p.V → p.V → ℚ
  | .inl o, .inl q => p.across o q
  | .inl o, .inr a | .inr a, .inl o => p.up o a + p.unused o a
  | .inr _, .inr _ => 0

@[simp] lemma send_rot (e : p.Perm) (o : p.Out) : p.send (p.rotO e o) = p.send o := by
  cases o with
  | inl => rfl
  | inr a => change p.rate (p.rotH e a).val.card = _; simp [send]

@[simp] lemma up_rot (e : p.Perm) (o : p.Out) (a : p.High) :
    p.up (p.rotO e o) (p.rotH e a) = p.up o a := by
  unfold up
  rw [send_rot]
  exact share_rot _ _ _ (by simp [nexts]) _ _

@[simp] lemma across_rot (e : p.Perm) (o q : p.Out) :
    p.across (p.rotO e o) (p.rotO e q) = p.across o q := by
  unfold across
  rw [send_rot]
  exact share_rot _ _ _ (by simp [ends]) _ _

@[simp] lemma unused_rot (e : p.Perm) (o : p.Out) (a : p.High) :
    p.unused (p.rotO e o) (p.rotH e a) = p.unused o a := by
  have eq : Sum.inr (p.rotH e a) = p.rotO e (.inr a) := rfl
  simp [unused, eq]

lemma weight_rot (e : p.Perm) (v w : p.V) :
    p.weight (p.rot e v) (p.rot e w) = p.weight v w := by
  cases v <;> cases w <;> simp [weight, rot]

lemma across_symm (o q : p.Out) : p.across o q = p.across q o := by
  by_cases h : p.pair o q
  · rcases o with s|u
    · exact (p.kr.ne h.1).elim
    rcases q with s|v
    · exact (p.kr.ne h.2.1).elim
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq u.val v.val
      ((show u.val.card = p.r from h.1).trans h.2.1.symm)
    have eq : p.rotO e (.inr u) = .inr v := congrArg Sum.inr (Subtype.ext he : p.rotH e u = v)
    have hh := (p.pair_flip _ _).mp h
    have rh := (p.pair_rot e _ _).mpr h
    rw [eq] at rh
    rw [← p.across_rot e (.inr u) (.inr v), eq]
    simp [across, share, ends, hh, rh]
  · have hh := mt (p.pair_flip _ _).mpr h
    simp [across, share, ends, h, hh]

lemma up_supp {o : p.Out} {a : p.High} (h : p.up o a ≠ 0) : p.step o a := by
  by_contra f
  simp [up, share, nexts, f] at h

lemma weight_supp (v w : p.V) (h : p.weight v w ≠ 0) : p.graph.Adj v w := by
  suffices help : ∀ o a, p.up o a + p.unused o a ≠ 0 → p.step o a ∨ o = .inr a by
    rcases v with o|a <;> rcases w with q|b
    · change p.pair o q
      by_contra f
      simp [weight, across, share, ends, f] at h
    · exact help _ _ h
    · exact help _ _ h
    · exact (h rfl).elim
  intro o a h
  by_cases e : o = .inr a
  · exact .inr e
  · exact .inl (p.up_supp (by simpa [unused,e] using h))

lemma weight_nonneg (v w : p.V) : 0 ≤ p.weight v w := by
  have sn : ∀ o, 0 ≤ p.send o := by
    rintro (s|a)
    · exact zero_le_one
    · exact (p.rate_bounds a).1
  have hn : ∀ o a, 0 ≤ p.unused o a := by
    intro o a
    unfold unused
    split
    · exact sub_nonneg.mpr (p.rate_bounds a).2
    · exact le_rfl
  have ns : ∀ {β : Type} (s : Finset β) o a, 0 ≤ share s (p.send o) a := by
    intro β s o a
    unfold share
    split
    · exact div_nonneg (sn _) (by positivity)
    · exact le_rfl
  rcases v with o|a <;> rcases w with q|b
  · exact ns _ _ _
  · exact add_nonneg (ns _ _ _) (hn _ _)
  · exact add_nonneg (ns _ _ _) (hn _ _)
  · exact le_rfl

lemma output (o : p.Out) :
    (∑ q, p.across o q) + (∑ a, p.up o a) = p.send o := by
  obtain ⟨lo,hi,c⟩ := p.bounds o
  have half := p.half
  rcases hi.eq_or_lt with h|h
  · have hn : (p.ends o).Nonempty := by
      have hc : (p.label o)ᶜ.card ≥ p.r := by
        rw [card_compl, Fintype.card_fin]
        omega
      obtain ⟨s,hs,he⟩ := exists_subset_card_eq hc
      let a : p.High := ⟨s, he.symm ▸ ⟨p.kr,le_rfl⟩⟩
      exact ⟨.inr a, mem_filter.mpr ⟨mem_univ _, h, he,
        disjoint_left.mpr fun x hx hy => mem_compl.mp (hs hy) hx⟩⟩
    have z : ∀ a, p.up o a = 0 := by
      intro a
      by_contra hn
      have e := (p.up_supp hn).1
      have := a.property.2
      omega
    rw [show (∑ q, p.across o q) = _ from share_sum _ hn _, show (∑ a, p.up o a) = 0 by simp [z], add_zero]
  · have hn : (p.nexts o).Nonempty := by
      obtain ⟨s,hs,_,he⟩ := exists_subsuperset_card_eq (subset_univ (p.label o))
        (c.trans (Nat.le_succ _)) (by rw [card_univ, Fintype.card_fin]; omega)
      exact ⟨⟨s,by omega⟩, mem_filter.mpr ⟨mem_univ _, he, hs⟩⟩
    have z : ∀ q, p.across o q = 0 := by simp [across,share,ends,pair,h.ne]
    rw [show (∑ q, p.across o q) = 0 by simp [z], zero_add]
    exact share_sum _ hn _

def level (j : ℕ) := univ.filter fun a : p.High => a.val.card = j
lemma level_size (j : ℕ) (lo : p.k < j) (hi : j ≤ p.r) :
    (p.level j).card = p.m.choose j := by
  have e : Fintype.card {s : Finset p.X // s.card = j} = p.m.choose j := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [← e]
  rw [← card_univ]
  refine card_bij (fun a ha => ⟨a.val, (mem_filter.mp ha).2⟩)
    (fun _ _ => mem_univ _) ?_ ?_
  · intro a ha b hb h
    exact Subtype.ext (congrArg (fun x : {s : Finset p.X // s.card = j} => x.val) h)
  · rintro ⟨s,hs⟩ _
    exact ⟨⟨s,by omega⟩, mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

lemma mass_rank (j : ℕ) (lo : p.k ≤ j) (hi : j < p.r) :
    (∑ o : p.Out, if p.rank o = j then p.send o else 0) = (p.t : ℚ) := by
  rw [Fintype.sum_sum_type]
  rcases lo.eq_or_lt with rfl|lt
  · have h : ∀ a : p.High, a.val.card ≠ p.k := fun a => a.property.1.ne'
    simp [rank, send, p.nstart, h]
  · have h₀ := p.half
    have hc : (0:ℚ) < p.m.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ p.m)
    rw [← sum_filter, ← sum_filter]
    have he : (univ.filter fun s : p.Start => p.rank (.inl s) = j) = ∅ := by simp [rank,lt.ne]
    rw [he,sum_empty,zero_add]
    change (∑ a ∈ p.level j, p.rate a.val.card) = _
    calc
      _ = ∑ _a ∈ p.level j, p.rate j := sum_congr rfl fun a ha =>
        congrArg p.rate (mem_filter.mp ha).2
      _ = _ := by simp [rate, p.level_size j lt hi.le, hc.ne', mul_div_cancel₀]

lemma incoming (a : p.High) : ∑ o, p.up o a = p.rate a.val.card := by
  let j := a.val.card
  obtain ⟨lo,hi⟩ := a.property
  have hk : p.k < j := lo
  have hr : j ≤ p.r := hi
  have h₀ := p.half
  have hc : (0:ℚ) < p.m.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ p.m)
  have total : (∑ b ∈ p.level j, ∑ o, p.up o b) = (p.t : ℚ) := by
    rw [sum_comm, ← p.mass_rank (j-1) (by omega) (by omega)]
    refine sum_congr rfl fun o _ => ?_
    split
    next h =>
      have ne : p.rank o ≠ p.r := by omega
      have z : ∀ q, p.across o q = 0 := by simp [across,share,ends,pair,ne]
      have out := p.output o
      simp only [z, sum_const_zero, zero_add] at out
      rw [← out]
      apply sum_subset (subset_univ _)
      intro b _ hn
      by_contra hu
      have e := (p.up_supp hu).1
      exact hn (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    next h =>
      apply sum_eq_zero
      intro b hb
      have hb' : b.val.card = j := (mem_filter.mp hb).2
      by_contra hu
      have e := (p.up_supp hu).1
      omega
  have uniform : ∀ b ∈ p.level j, (∑ o, p.up o b) = ∑ o, p.up o a := by
    intro b hb
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq b.val a.val (mem_filter.mp hb).2
    have eq : p.rotH e b = a := Subtype.ext he
    exact Fintype.sum_equiv (p.rotO e) _ _ fun o => by rw [← eq, up_rot]
  rw [sum_congr rfl uniform, sum_const, nsmul_eq_mul, p.level_size j hk hr] at total
  exact (eq_div_iff hc.ne').mpr ((mul_comm _ _).trans total)

lemma degree (v : p.V) : ∑ w, p.weight v w = 1 := by
  rw [Fintype.sum_sum_type]
  rcases v with o|a
  · simp only [weight, sum_add_distrib, ← add_assoc, p.output]
    rcases o with s|a
    · simp [send, unused]
    · simp [send, unused]
  · simp only [weight, sum_add_distrib, p.incoming, sum_const_zero, add_zero]
    simp [unused]

def fractional : Weights p.graph where
  w := p.weight
  sym := by
    rintro (o|a) (q|b) <;> try rfl
    exact p.across_symm o q
  nonneg := p.weight_nonneg
  supp := p.weight_supp
  deg := p.degree

theorem matching : ∃ M : p.graph.Subgraph, M.IsPerfectMatching := by
  apply p.fractional.perfect (fun i : p.X × p.X => p.rot (Equiv.swap i.1 i.2))
  · exact fun i => p.weight_rot _
  · exact fun i => p.moved _ _
  · exact fun A h => p.fixed A (fun a b => h (a,b))
  · simp only [V, Out, Fintype.card_sum, p.nstart]
    rw [add_assoc]
    exact p.even.add (Even.add_self _)

end Band
end
end Stump
