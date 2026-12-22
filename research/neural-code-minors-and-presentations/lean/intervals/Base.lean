import Model
namespace Neural
open Finset
abbrev R := Fin 6
abbrev F := Family R

-- The lower family is already relabeled. Row 5 is the empty word.
def B : F := {∅,{1},{0,1},{3},{1,4},{1,2,4}}
def U : F := {∅,{0},{1},{0,1},{2},{0,2},{3},{0,2,3},{1,4},{1,2,4}}
def E : F := {{0},{2},{0,2},{0,2,3}}
set_option maxHeartbeats 4000000

theorem rigid_test : ∀ b : R, ({b} : Finset R) ∈ U →
    ∀ a : R, a ≠ b → ({a,b} : Finset R) ∈ U →
    ∀ e : R, e ≠ a → e ≠ b → ({b,e} : Finset R) ∈ U →
    ∀ c : R, c ≠ a → c ≠ b → c ≠ e → ({b,c,e} : Finset R) ∈ U →
    ∀ d : R, d ≠ a → d ≠ b → d ≠ c → d ≠ e → ({d} : Finset R) ∈ U →
    a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4 := by decide +kernel

theorem rigid (p : R ≃ R) (h : move p B ⊆ U) : p = Equiv.refl R := by
  have k := image_subset_iff.mp h
  have kp := rigid_test (p 1) (by simpa using k {1} (by decide +kernel))
    (p 0) (p.injective.ne (by decide)) (by simpa using k {0,1} (by decide +kernel))
    (p 4) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (by simpa using k {1,4} (by decide +kernel))
    (p 2) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (by simpa using k {1,2,4} (by decide +kernel))
    (p 3) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (by simpa using k {3} (by decide +kernel))
  obtain ⟨a,b,c,d,e⟩ := kp
  have f : p 5 = 5 := by
    obtain ⟨x,hx⟩ := p.surjective 5
    fin_cases x <;> simp_all
  apply Equiv.ext; intro x
  fin_cases x <;> assumption

theorem bzero : ∅ ∈ B := by decide +kernel
theorem usep : ∀ x y : R, (∀ s ∈ B, x ∈ s ↔ y ∈ s) → x = y := by decide +kernel
theorem blank : ∀ s ∈ U, (5 : R) ∉ s := by decide +kernel
theorem bu : B ⊆ U := by decide +kernel
theorem bc : ClosedUnderMeet B := by decide +kernel
theorem uc : ClosedUnderMeet U := by decide +kernel
theorem diff : U \ B = E := by decide +kernel

def Good (S : F) := B ⊆ S ∧ S ⊆ U ∧ ClosedUnderMeet S

def code (S : F) (h : Good S) : Code :=
  ⟨R,inferInstance,inferInstance,S,h.1 bzero,h.2.2,
    ⟨5,fun s hs => blank s (h.2.1 hs)⟩,
    fun x y e => usep x y (fun s hs => e s (h.1 hs))⟩
def L := code B ⟨Subset.rfl,bu,bc⟩
def H := code U ⟨bu,Subset.rfl,uc⟩

def opts : Finset F := {∅,{{0}},{{2}},{{0},{2}},{{0},{2},{0,2}},{{0},{2},{0,2,3}},E}
end Neural
