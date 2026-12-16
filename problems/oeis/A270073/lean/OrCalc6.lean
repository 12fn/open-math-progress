import OrOptimal6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

lemma span_turn (u v : Point) (k : ℤ) (w : Point) :
    InSpan (v.comb u 1 (-k)) u w ↔ InSpan u v w := by
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨j-k*i,i,?_⟩
    simp only [comb];congr 1 <;> ring
  rintro ⟨i,j,rfl⟩
  refine ⟨j,i+k*j,?_⟩
  simp only [comb];congr 1 <;> ring

lemma span_swap (u v w : Point) : InSpan v u w ↔ InSpan u v w := by
  constructor <;> rintro ⟨i,j,rfl⟩ <;> refine ⟨j,i,?_⟩ <;>
    simp only [comb] <;> congr 1 <;> ring

lemma span_flip (u v w : Point) : InSpan u (v.comb v (-1) 0) w ↔ InSpan u v w := by
  constructor <;> rintro ⟨i,j,rfl⟩ <;> refine ⟨i,-j,?_⟩ <;>
    simp only [comb] <;> congr 1 <;> ring

def nearest (a b : ℤ) :=
  if 2*(b-a*(b/a))≤a then b/a else b/a+1

lemma centered (ha : 0<a) (b : ℤ) : -a≤2*(b-a*nearest a b) ∧ 2*(b-a*nearest a b)≤a := by
  have hh := Int.emod_add_mul_ediv b a
  have hl := Int.emod_nonneg b ha.ne'
  have hu := Int.emod_lt_of_pos b ha
  unfold nearest
  split
  · omega
  rw [mul_add,mul_one];omega

def compute (a b c : ℤ) (u v : Point) : ℤ :=
  let k := nearest a b
  let r := v.comb u 1 (-k)
  let e := b-a*k
  let t := c-2*b*k+a*k^2
  if _h : 0<a ∧ t<a then compute t e a r u
  else if 0≤e then best a e t u r else best a (-e) t u (r.comb r (-1) 0)
termination_by a.toNat
decreasing_by
  simp only [t,k] at _h
  omega
end FourSquareRefinement.Oriented
