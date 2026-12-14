import DivGood5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

def bad (q : ℕ) (f : Spin) :=
  (q:ℤ) ∣ pivot f ∧ (q:ℤ) ∣ A f ∧ (q:ℤ) ∣ C f

def line (f : Spin) (α : ZMod q) :=
  (f.b:ZMod q)=α*f.c ∧ (f.d:ZMod q)=α*f.a

def root (α : ZMod q) := α^4+4=0

lemma in_line [Fact q.Prime] {a b c d : ZMod q} (h : a*b=c*d)
    (h₁ : 4*a^4+d^4=0) (h₂ : 4*c^4+b^4=0) (hn : a≠0 ∨ c≠0) :
    ∃ α : ZMod q, root α ∧ b=α*c ∧ d=α*a := by
  rcases hn with ha|hc
  · refine ⟨d/a,?_,?_,(div_mul_cancel₀ _ ha).symm⟩
    · unfold root
      field_simp
      linear_combination h₁
    field_simp
    linear_combination h
  refine ⟨b/c,?_,(div_mul_cancel₀ _ hc).symm,?_⟩
  · unfold root
    field_simp
    linear_combination h₂
  field_simp
  linear_combination -h

lemma entries [Fact q.Prime] (hb : bad q f) :
    (f.a:ZMod q)*f.b=(f.c:ZMod q)*f.d ∧ 4*(f.a:ZMod q)^4+(f.d:ZMod q)^4=0 ∧
    4*(f.c:ZMod q)^4+(f.b:ZMod q)^4=0 := by
  obtain ⟨hm,ha,hc⟩ := hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm ha hc
  rw [A] at ha
  rw [C] at hc
  push_cast at ha hc
  simp only [hm,zero_pow (by decide : 2≠0),mul_zero,zero_add] at ha hc
  unfold pivot at hm
  push_cast at hm
  exact ⟨sub_eq_zero.mp hm,ha,hc⟩

end FourSquareRefinement.Avoid
