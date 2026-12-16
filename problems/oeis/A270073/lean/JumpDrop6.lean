import JumpBase6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

lemma decrease (hp : 0<D) (hs : disc s=D) (ha : 0<s.A)
    (hj : 2*|(drop s j).B|≤ s.A) (ht : 0<(drop s j).A) :
    4*(drop s j).A<s.A ∧ 4*D<s.A^2 := by
  have hv := (drop_disc s j).trans hs
  rw [disc] at hv
  have hc : (drop s j).C=s.A := rfl
  rw [hc] at hv
  have hq := mul_self_le_mul_self (by positivity) hj
  rw [mul_mul_mul_comm,← sq,← sq |(drop s j).B|,sq_abs] at hq
  constructor
  · apply lt_of_mul_lt_mul_right _ ha.le
    nlinarith only [hv,hq,hp]
  nlinarith only [hv,hq,mul_pos ht ha]

def limit (D a : ℤ) (l : List ℤ) :=
  ∀ i : ℕ, i+2≤l.length → 4*16^i*D<a^2

lemma limit_push {l : List ℤ} (ha : 0<a) (hb : 0<b) (h : 4*b<a)
    (hq : 4*D<a^2) (hl : limit D b l) (j : ℤ) : limit D a (l++[j]) := by
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  cases i with
  | zero => simpa using hq
  | succ i =>
    have hh := hl i (by omega)
    have hs : (4*b)^2<a^2 := by nlinarith
    rw [pow_succ]
    linarith only [hs,hh]

end FourSquareRefinement.Nearest
