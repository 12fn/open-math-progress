import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
namespace Upper
abbrev Lab := Fin 19

inductive Branch
| leaf (x : Lab)
| fork (u v : Branch)

open Branch

def tips : Branch → Finset Lab
  | leaf x => {x}
  | fork u v => tips u ∪ tips v

def simple : Branch → Prop
  | leaf _ => True
  | fork u v => simple u ∧ simple v ∧ Disjoint (tips u) (tips v)

def Both (a b : Lab) (t : Branch) := a ∈ tips t ∧ b ∈ tips t

-- The outgroup c separates first, leaving the pair a,b together.
inductive Triple (a b c : Lab) : Branch → Prop
  | hereL {u v} : Both a b u → c ∈ tips v → Triple a b c (fork u v)
  | hereR {u v} : Both a b v → c ∈ tips u → Triple a b c (fork u v)
  | left {u v} : Triple a b c u → Triple a b c (fork u v)
  | right {u v} : Triple a b c v → Triple a b c (fork u v)

def Common (s t : Branch) := ∃ a b c, a ≠ b ∧ Triple a b c s ∧ Triple a b c t

def n (s t : Branch) := (tips s ∩ tips t).card

theorem le_fork (x u v : Branch) : n x (fork u v) ≤ n x u + n x v := by
  simp only [n,tips,Finset.inter_union_distrib_left]
  apply Finset.card_union_le

theorem cross {x y u v : Branch}
    (h : (2 ≤ n x u ∧ 1 ≤ n y v) ∨ (2 ≤ n x v ∧ 1 ≤ n y u) ∨
         (2 ≤ n y u ∧ 1 ≤ n x v) ∨ (2 ≤ n y v ∧ 1 ≤ n x u)) :
    Common (fork x y) (fork u v) := by
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp p <;>
    obtain ⟨c,hc⟩ := Finset.card_pos.mp q <;>
    rw [Finset.mem_inter] at ha hb hc <;>
    refine ⟨a,b,c,hab,?_,?_⟩ <;>
    first
    | exact .hereL ⟨ha.1,hb.1⟩ hc.1
    | exact .hereR ⟨ha.1,hb.1⟩ hc.1
    | exact .hereL ⟨ha.2,hb.2⟩ hc.2
    | exact .hereR ⟨ha.2,hb.2⟩ hc.2

theorem nonempty_tips (t : Branch) : (tips t).Nonempty := by
  induction t with
  | leaf a => exact ⟨a,by simp [tips]⟩
  | fork a b h _ =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,Finset.mem_union_left _ hx⟩

theorem twoColour (x y t : Branch)
    (a : 2 ≤ n x t) (b : 2 ≤ n y t) (h : 5 ≤ n x t + n y t) :
    Common (fork x y) t := by
  induction t with
  | leaf z =>
    have : n x (leaf z) ≤ 1 := by
      unfold n; apply le_trans (Finset.card_le_card Finset.inter_subset_right); simp [tips]
    omega
  | fork u v hu hv =>
    have p := le_fork x u v
    have q := le_fork y u v
    by_cases l : 2 ≤ n x u ∧ 2 ≤ n y u ∧ 5 ≤ n x u + n y u
    · obtain ⟨i,j,k,ne,g,t⟩ := hu l.1 l.2.1 l.2.2
      exact ⟨i,j,k,ne,g,.left t⟩
    by_cases r : 2 ≤ n x v ∧ 2 ≤ n y v ∧ 5 ≤ n x v + n y v
    · obtain ⟨i,j,k,ne,g,t⟩ := hv r.1 r.2.1 r.2.2
      exact ⟨i,j,k,ne,g,.right t⟩
    apply cross
    omega
end Upper
