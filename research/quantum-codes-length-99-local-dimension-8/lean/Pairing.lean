import Certificate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

namespace Q99
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
abbrev J := Fin 7
abbrev Word := I → K
abbrev Coef := J → K

def tr (u : K) : K := total (sqn u) 7

theorem tr_eq (u : K) : tr u = ∑ j : J, u ^ 2 ^ j.val := by
  simp only [tr, total_eq, sqn_eq]

theorem tr_add (u v : K) : tr (u+v) = tr u + tr v := by
  simp only [tr_eq, add_pow_char_pow _ _ 2, Finset.sum_add_distrib]

theorem tr_zero : tr 0 = 0 := by decide +kernel
theorem tr_one : tr 1 = 1 := by decide +kernel

theorem tr_sq (u : K) : tr (u^2) = tr u := by
  have h := K.bySweep (p:=fun v => (tr (sqn v 1)).v == (tr v).v)
    (by decide +kernel) u
  simp only [sqn_eq, pow_one, beq_iff_eq] at h
  exact K.ext h

theorem binary (u : K) : tr u = 0 ∨ tr u = 1 := by
  have h := K.bySweep (p:=fun v => ((tr v).v == 0) || ((tr v).v == 1))
    (by decide +kernel) u
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp K.ext K.ext

lemma tr_test {z : K} (h : ∀ u : K, tr (z*u) = 0) : z = 0 := by
  by_contra hn
  have hz := h z⁻¹
  rw [mul_inv_cancel₀ hn, tr_one] at hz
  exact one_ne_zero hz

lemma tr_sum {α : Type} (s : Finset α) (g : α → K) :
    tr (∑ i ∈ s, g i) = ∑ i ∈ s, tr (g i) := by
  simp only [tr_eq, sum_pow_char_pow 2]
  apply Finset.sum_comm

private lemma collect {R : Type} [AddCommMonoid R] (p q r s t u v w : R) :
    p+q+(r+s)+(t+u)+(v+w) = p+r+t+v+(q+s+u+w) := by ac_rfl

lemma L_add (i : ℕ) (u v : K) : L i (u+v) = L i u + L i v := by
  simp only [L, sqn_eq, mul_add, add_pow_char_pow _ _ 2]
  exact collect _ _ _ _ _ _ _ _

lemma tr_shift (u v : K) (n m : ℕ) (h : n+m=7) :
    tr (u^(2^n) * v) = tr (u * v^(2^m)) := by
  have H (w : K) (j : ℕ) : tr (w ^ (2^j)) = tr w := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, tr_sq, ih]
  have hk : u^(2^7) = u := by
    rw [show (2:ℕ)^7 = Fintype.card K from K.size.symm]
    exact FiniteField.pow_card _
  rw [←H (u^(2^n)*v) m, mul_pow, ←pow_mul, ←pow_add, h, hk]

def form (i : I) (u v : K) := tr (L i.val u * v)
def half (i : I) (u v : K) := a i.val*u*v^2 + b i.val*u*v^4

private lemma reorder {R : Type} [CommSemiring R] (p q u v : R) :
    p*u^(2^1)*v + q*u^(2^2)*v + p*u*v^(2^1) + q*u*v^(2^2) =
    p*u*v^2 + q*u*v^4 + (p*v*u^2 + q*v*u^4) := by ring

lemma expand (i : I) (u v : K) : form i u v = tr (half i u v + half i v u) := by
  simp only [form, L, sqn_eq, add_mul, tr_add,
    tr_shift (a _ * u) v 6 1 (by decide), tr_shift (b _ * u) v 5 2 (by decide)]
  rw [←tr_add, ←tr_add, ←tr_add, ←tr_add]
  unfold half
  exact congrArg tr (reorder _ _ _ _)

theorem alternating (i : I) (u : K) : form i u u = 0 := by
  rw [expand, CharTwo.add_self_eq_zero, tr_zero]

theorem symmetric (i : I) (u v : K) : form i u v = form i v u := by
  rw [expand, expand, add_comm]

theorem local_radical (i : I) (u : K) :
    (∀ v : K, form i u v = 0) ↔ u = 0 ∨ u = 1 := by
  rw [←radical i]
  exact ⟨tr_test, fun h v => by rw [form, h, zero_mul, tr_zero]⟩

def pair (w z : Word) := tr (∑ i, L i.val (w i) * z i)
def ev (c : Coef) (i : I) : K := ∑ j, c j * (site i) ^ j.val

private lemma extract {R : Type} [CommSemiring R] (d c f u : R) (j k n : ℕ) :
    d * (c * u^j) * (f * u^k)^n = c * f^n * (d * u^(j+k*n)) := by
  rw [mul_pow, pow_add, pow_mul]
  ring

lemma twist (d : ℕ → K) (n : ℕ)
    (h : ∀ j k : J, ∑ i : I, d i.val * site i ^ (j.val + k.val * 2^n) = 0)
    (c f : Coef) :
    ∑ i : I, d i.val * ev c i * (ev f i) ^ (2^n) = 0 := by
  simp only [ev, sum_pow_char_pow 2, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [extract, ←Finset.mul_sum, h j k, mul_zero]

lemma half_sum (c f : Coef) : ∑ i, half i (ev c i) (ev f i) = 0 := by
  unfold half
  change ∑ i : I, (a i.val*ev c i*ev f i^(2^1) + b i.val*ev c i*ev f i^(2^2)) = 0
  rw [Finset.sum_add_distrib, twist a 1 (by
    intro j k
    apply momentA
    have := j.isLt
    have := k.isLt
    omega) c f, twist b 2 (by
    intro j k
    apply momentB
    have := j.isLt
    have := k.isLt
    omega) c f, add_zero]

theorem commute (c f : Coef) : pair (ev c) (ev f) = 0 := by
  rw [pair,tr_sum]
  change ∑ i, form i (ev c i) (ev f i) = 0
  simp_rw [expand]
  rw [←tr_sum, Finset.sum_add_distrib, half_sum, half_sum, add_zero, tr_zero]

#print axioms local_radical
#print axioms commute
end Q99
