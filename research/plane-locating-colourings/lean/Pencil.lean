import Code
import Mathlib.Tactic.LinearCombination

namespace Plane
open Function Fintype
variable {F : Type} [Field F]
abbrev S (F : Type) := (F × F) ⊕ Option F
-- Points (x,y), directions, vertical direction. Dual line parameter is
-- (m,b) for y=mx-b, then vertical lines and the line at infinity.
def inc : S F → S F → Prop
  | .inl (x,y), .inl (m,b) => y + b = x * m
  | .inl (x,_), .inr d => some x = d
  | .inr d, .inl (m,_) => d = some m
  | .inr d, .inr e => d = none ∨ e = none

theorem mirror (a b : S F) : inc a b ↔ inc b a := by
  rcases a with ⟨x,y⟩|a <;> rcases b with ⟨m,b⟩|b <;>
    simp [inc, add_comm, mul_comm, or_comm, eq_comm]

def pt : Option F → F → S F
  | some x,y => .inl (x,y)
  | none,y => .inr (some y)

omit [Field F] in
lemma pt_inj {a b : Option F} {x y : F} (h : pt a x = pt b y) : a = b ∧ x = y := by
  cases a <;> cases b <;> simp_all [pt]

lemma pencil (a b : Option F) (x : F) : inc (pt a x) (.inr b) ↔ a = b := by
  cases a <;> simp [inc,pt,eq_comm]

def proj (e : F × F) (x : F) := x * e.1 - e.2
lemma aff (x y : F) (e : F × F) : inc (pt (some x) y) (.inl e) ↔ y = proj e x := by
  simp [pt,inc,proj,eq_sub_iff_add_eq]

variable {t m : ℕ}

lemma one_meet (s : Fin t ↪ F) (ht : 0 < t) (a b : F × F) (hne : a ≠ b) :
    ∃ j, ∀ i, i ≠ j → proj a (s i) ≠ proj b (s i) := by
  by_cases ex : ∃ j, proj a (s j) = proj b (s j)
  · obtain ⟨j,hj⟩ := ex
    refine ⟨j, fun i hij hi => hne ?_⟩
    have hs := s.injective.ne hij
    unfold proj at hj hi
    have eq : (s i - s j) * (a.1 - b.1) = 0 := by
      linear_combination hi - hj
    have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hs))
    rw [e] at hj
    exact Prod.ext e (sub_right_inj.mp hj)
  · exact ⟨⟨0,ht⟩,fun i _ hi => ex ⟨i,hi⟩⟩

abbrev Tag (t m : ℕ) := Option (Fin t ⊕ Fin m)

def mark (s : Fin t ↪ F) (M : Fin t → F → Bool)
    (D : Option F ↪ (Fin m → Bool)) (u : Fin m ↪ F) : Tag t m → S F → Prop
  | none, p => p = .inr none
  | some (.inl i), p => ∃ y, p = pt (some (s i)) y ∧ M i y = true
  | some (.inr j), p => ∃ a, p = pt a (u j) ∧
      (∀ i, a ≠ some (s i)) ∧ D a j = true

section
variable (s : Fin t ↪ F) (M : Fin t → F → Bool)
    (D : Option F ↪ (Fin m → Bool)) (u : Fin m ↪ F)
local notation "R" => mark s M D u

omit [Field F] in
lemma mark_unique (c d : Tag t m) (p : S F) (hc : R c p) (hd : R d p) : c = d := by
  rcases c with _|i|j <;> rcases d with _|k|l <;> simp only [mark] at hc hd
  · rfl
  · obtain ⟨_,h,_⟩ := hd
    simp [hc,pt] at h
  · obtain ⟨a,h,_⟩ := hd
    cases a <;> simp [hc,pt] at h
  · obtain ⟨_,h,_⟩ := hc
    simp [hd,pt] at h
  · obtain ⟨_,h,_⟩ := hc
    obtain ⟨_,g,_⟩ := hd
    rw [s.injective (Option.some.inj (pt_inj (h.symm.trans g)).1)]
  · obtain ⟨_,h,_⟩ := hc
    obtain ⟨_,g,n,_⟩ := hd
    exact (n i (pt_inj (g.symm.trans h)).1).elim
  · obtain ⟨a,h,_⟩ := hc
    cases a <;> simp [hd,pt] at h
  · obtain ⟨_,h,n,_⟩ := hc
    obtain ⟨_,g,_⟩ := hd
    exact (n k (pt_inj (h.symm.trans g)).1).elim
  · obtain ⟨_,h,_⟩ := hc
    obtain ⟨_,g,_⟩ := hd
    rw [u.injective (pt_inj (h.symm.trans g)).2]

def sees (r : Tag t m → S F → Prop) (l : S F) (c : Tag t m) :=
  ∃ p, inc p l ∧ r c p

lemma axis (a : Option F) (i : Fin t) (full : ∀ i, ∃ y, M i y = true) :
    sees R (.inr a) (some (.inl i)) ↔ a = some (s i) := by
  obtain ⟨y,hy⟩ := full i
  constructor
  · rintro ⟨p,h,z,rfl,_⟩
    exact ((pencil _ _ _).mp h).symm
  · rintro rfl
    exact ⟨_,(pencil _ _ _).mpr rfl,y,rfl,hy⟩

lemma unused (a : Option F) (ha : ∀ i, a ≠ some (s i)) (j : Fin m) :
    sees R (.inr a) (some (.inr j)) ↔ D a j = true := by
  constructor
  · rintro ⟨p,h,b,rfl,_,hb⟩
    rwa [← (pencil _ _ _).mp h]
  · exact fun h => ⟨_,(pencil _ _ _).mpr rfl,a,rfl,ha,h⟩

lemma ordinary (e : F × F) (i : Fin t) :
    sees R (.inl e) (some (.inl i)) ↔ M i (proj e (s i)) = true := by
  constructor
  · rintro ⟨p,h,y,rfl,hy⟩
    rwa [← (aff _ _ _).mp h]
  · exact fun h => ⟨_,(aff _ _ _).mpr rfl,_,rfl,h⟩

lemma resolves (full : ∀ i, ∃ y, M i y = true)
    (sep : Injective (fun e i => M i (proj e (s i)))) : Injective (sees R) := by
  have apex (a : Option F) : sees R (.inr a) none :=
    ⟨.inr none, Or.inl rfl, rfl⟩
  have off (e : F × F) : ¬sees R (.inl e) none := by
    rintro ⟨p,h,rfl⟩
    simp [inc] at h
  rintro (e|a) (f|b) h
  · apply congrArg Sum.inl
    apply sep
    funext i
    exact Bool.eq_iff_iff.mpr (by rw [← ordinary s M D u, ← ordinary s M D u, h])
  · exact (off e (h.symm ▸ apex b)).elim
  · exact (off f (h ▸ apex a)).elim
  · apply congrArg Sum.inr
    have iff (i : Fin t) : a = some (s i) ↔ b = some (s i) := by
      rw [← axis s M D u a i full, ← axis s M D u b i full, h]
    by_cases ex : ∃ i, a = some (s i)
    · obtain ⟨i,hi⟩ := ex
      exact hi.trans ((iff i).mp hi).symm
    have ha : ∀ i, a ≠ some (s i) := fun i hi => ex ⟨i,hi⟩
    have hb : ∀ i, b ≠ some (s i) := fun i hi => ha i ((iff i).mpr hi)
    apply D.injective
    funext j
    exact Bool.eq_iff_iff.mpr (by rw [← unused s M D u a ha, ← unused s M D u b hb, h])
end
end Plane
