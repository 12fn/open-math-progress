import TenSmooth6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

open ExtraFilter
lemma positions (h : eligible p q) :
    q%40=7 ∨ q%40=11 ∨ q%40=19 ∨ q%40=23 := by
  have hp := h.1
  have ho := h.2.1
  have hx := same h
  have hz := (quick_of h).1
  unfold badTen oddFive at hx
  simp only [bne_iff_ne] at hx
  by_cases ht : q%5=2 ∨ q%5=3
  · have hh : (q%5==2 || q%5==3)=true := by simpa using ht
    rw [hh] at hx
    simp at hx
    omega
  have hh : (q%5==2 || q%5==3)=false := by simp;omega
  rw [hh] at hx
  simp at hx
  omega

instance (q x y a b : ℕ) : Decidable (smooth q x y a b) := by unfold smooth;infer_instance

def read (q z : ℕ) :=
  let x := z%1024
  let y := z/1024%512
  let a := z/524288%8192
  smooth q x y a (D x y/q/a)
instance (q z : ℕ) : Decidable (read q z) := by unfold read;infer_instance

abbrev test (q z : ℕ) := 1487≤q → q.gcd (Nat.factorial 316)=1 → read q z

abbrev row (i z : ℕ) :=
  test (40*i+7) z ∧ test (40*i+11) (z >>> 32) ∧
  test (40*i+19) (z >>> 64) ∧ test (40*i+23) (z >>> 96)

abbrev sectionTest (k z : ℕ) :=
  ∀ j : Fin 100, row (100*k+j.val) (z >>> (128*j.val))
end FourSquareRefinement.TenSieve
