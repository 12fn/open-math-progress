import Census

namespace UBP
open List

def IsType (k : Nat) (s : Shape) : Prop :=
  s ≠ [] ∧ s.sum ≤ k ∧ (∀ x ∈ s, 2 ≤ x) ∧ s.Pairwise (· ≥ ·)

theorem pool_spec (s : Shape) (d cap w : Nat) :
    s ∈ pool d cap w ↔ s.length ≤ d ∧ s.sum ≤ w ∧
      (∀ x ∈ s, 2 ≤ x ∧ x ≤ cap) ∧ s.Pairwise (· ≥ ·) := by
  induction d generalizing s cap w with
  | zero => cases s <;> simp [pool]
  | succ d ih =>
    cases s with
    | nil => simp [pool]
    | cons x xs =>
      simp only [List.forall_mem_cons, List.pairwise_cons]
      simp only [pool, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_range, List.mem_map, List.cons.injEq, List.length_cons,
        List.sum_cons]
      constructor
      · rintro ⟨j,h,u,hu,rfl,rfl⟩
        obtain ⟨len,b,mem,pw⟩ := (ih ..).mp hu
        refine ⟨by omega, by omega, ⟨by omega, ?_⟩, ?_, pw⟩
        · intro a ha
          have := mem a ha
          omega
        · exact fun a ha => (mem a ha).2
      · rintro ⟨len,b,⟨⟨hx,hc⟩,mem⟩,le,pw⟩
        refine ⟨x-2,by omega,xs, (ih ..).mpr ⟨by omega,by omega,?_,pw⟩, by omega,rfl⟩
        intro a ha
        have := le a ha
        exact ⟨(mem a ha).1, by omega⟩

theorem types_spec (k : Nat) (s : Shape) : s ∈ types k ↔ IsType k s := by
  have h : s ∈ types k ↔ s ≠ [] ∧ s ∈ pool k k k := by
    cases k with
    | zero => simp [types, pool]
    | succ k =>
      cases s with
      | nil => simp [types, pool]
      | cons => simp [types, pool]
  rw [h, pool_spec]
  constructor
  · rintro ⟨ne,_,b,m,pw⟩
    exact ⟨ne,b,fun i hi => (m i hi).1,pw⟩
  · rintro ⟨ne,b,m,pw⟩
    refine ⟨ne, (length_le_sum_of_one_le s (fun i hi => le_trans (by decide) (m i hi))).trans b,
      b, ?_,pw⟩
    intro a ha
    refine ⟨m a ha,?_⟩
    obtain ⟨l,r,rfl⟩ := append_of_mem ha
    simp only [sum_append,sum_cons] at b
    omega

-- One group per target part, with the remaining capacity filled by 1s.
def Fits (g : List Shape) (b : Shape) : Prop :=
  Forall₂ (fun (l : Shape) n => l.sum ≤ n) g b

def Grouping (xs bs : Shape) : Prop :=
  ∃ g, Fits g bs ∧ g.flatten.Perm xs

theorem place_head (x b : Nat) (bs c : Shape) :
    c ∈ places x (b::bs) ↔
      (x ≤ b ∧ c = (b-x)::bs) ∨ ∃ t ∈ places x bs, b::t = c := by
  rw [places]
  split <;> simp_all

theorem fill (x : Nat) (bs c : Shape) (g : List Shape)
    (hc : c ∈ places x bs) (fit : Fits g c) :
    ∃ t, Fits t bs ∧ t.flatten.Perm (x::g.flatten) := by
  induction bs generalizing c g with
  | nil => simp [places] at hc
  | cons b bs ih =>
    rcases (place_head ..).mp hc with ⟨le,rfl⟩|⟨d,hd,rfl⟩
    · obtain ⟨l,u,h,hu,rfl⟩ := forall₂_cons_right_iff.mp fit
      refine ⟨(x::l)::u, .cons ?_ hu, by simp⟩
      simp only [sum_cons]
      omega
    · obtain ⟨l,u,h,hu,rfl⟩ := forall₂_cons_right_iff.mp fit
      obtain ⟨t,ht,p⟩ := ih _ _ hd hu
      exact ⟨l::t, .cons h ht, (p.append_left l).trans perm_middle⟩

theorem unfill (x : Nat) (bs : Shape) (g : List Shape)
    (fit : Fits g bs) (mem : x ∈ g.flatten) :
    ∃ c ∈ places x bs, ∃ t, Fits t c ∧ g.flatten.Perm (x::t.flatten) := by
  induction bs generalizing g with
  | nil =>
    obtain rfl := forall₂_nil_right_iff.mp fit
    simp at mem
  | cons b bs ih =>
    obtain ⟨l,u,h,hu,rfl⟩ := forall₂_cons_right_iff.mp fit
    rw [flatten_cons, mem_append] at mem
    rcases mem with hmem|hmem
    · obtain ⟨p,q,rfl⟩ := append_of_mem hmem
      simp only [sum_append, sum_cons] at h
      refine ⟨(b-x)::bs,(place_head ..).mpr (.inl ⟨by omega,rfl⟩),
        (p++q)::u, .cons ?_ hu, ?_⟩
      · rw [sum_append]
        omega
      · simp only [flatten_cons, append_assoc, cons_append]
        exact perm_middle
    · obtain ⟨c,hc,t,ht,p⟩ := ih u hu hmem
      exact ⟨b::c,(place_head ..).mpr (.inr ⟨c,hc,rfl⟩),
        l::t, .cons h ht, (p.append_left l).trans perm_middle⟩

theorem pack_spec (xs bs : Shape) : pack xs bs = true ↔ Grouping xs bs := by
  induction xs generalizing bs with
  | nil =>
    have h : Grouping [] bs := by
      induction bs with
      | nil => exact ⟨[],.nil,.nil⟩
      | cons b bs ih =>
        obtain ⟨u,f,p⟩ := ih
        exact ⟨[]::u,.cons (Nat.zero_le b) f,p⟩
    exact iff_of_true rfl h
  | cons x xs ih =>
    rw [pack, any_eq_true]
    constructor
    · rintro ⟨c,hc,h⟩
      obtain ⟨g,fit,p⟩ := (ih c).mp h
      obtain ⟨t,f,q⟩ := fill x bs c g hc fit
      exact ⟨t,f,q.trans (p.cons x)⟩
    · rintro ⟨g,fit,p⟩
      obtain ⟨c,hc,t,f,q⟩ := unfill x bs g fit (p.mem_iff.mpr mem_cons_self)
      exact ⟨c,hc,(ih c).mpr ⟨t,f,(q.symm.trans p).cons_inv⟩⟩

theorem weight (xs bs : Shape) (h : Grouping xs bs) : xs.sum ≤ bs.sum := by
  obtain ⟨g,f,p⟩ := h
  rw [← p.sum_eq]
  clear p
  unfold Fits at f
  induction f with
  | nil => exact le_rfl
  | cons h _ ih => simp only [flatten_cons,sum_append,sum_cons]; exact Nat.add_le_add h ih

def LeType (a b : Shape) : Prop := b.getLastD 0 ≤ a.getLastD 0 ∧ Grouping b a

theorem below_spec (a b : Shape) : below a b = true ↔ LeType a b := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq, pack_spec, LeType]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,weight _ _ h.2⟩,h.2⟩⟩

open Finset in
theorem census_spec (k : Nat) (s : Finset Shape) :
    s ∈ census k ↔ (∀ a ∈ s, IsType k a) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ LeType a b := by
  classical
  simp only [census, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    mem_toFinset, types_spec]
  have aux (a b : Shape) : apart a b = true ↔ ¬ LeType a b ∧ ¬ LeType b a := by
    rw [← below_spec, ← below_spec]
    simp [apart]
  exact and_congr_right fun _ =>
    ⟨fun h a ha b hb ne => ((aux a b).mp (h a ha b hb ne)).1,
    fun h a ha b hb ne => (aux a b).mpr ⟨h a ha b hb ne, h b hb a ha ne.symm⟩⟩

end UBP
