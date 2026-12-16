import Local
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_cons (a : ℕ) (s : Multiset ℕ) (j : ℕ) :
    counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
  simp [counts, sigPolyVal, ← Nat.add_assoc]

lemma lucas_low {a : ℕ} (ha : a < p) (n : ℕ) :
    (n.choose a : ZMod p) = ((n%p).choose a : ZMod p) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := a) (p := p))
  simpa [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] using h

lemma periodic_counts (hp : ∀ e ∈ s, e < p) (i : ℕ) :
    (counts s (p+i) : ZMod p) = (counts s i : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    rw [counts_cons, counts_cons, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ih (fun e he => hp e (Multiset.mem_cons_of_mem he)),
      lucas_low ha, lucas_low ha (a+i), show a+(p+i) = p+(a+i) by omega, Nat.add_mod_left]

def chunk (s : Multiset ℕ) (r : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range r, C (counts s i) * X^i

lemma chunk_sum (s : Multiset ℕ) (r : ℕ) :
    gen s.sum (counts s) = (1-X)^(s.sum+1) * chunk s r + X^r * offsetGen s r := by
  induction r with
  | zero => simp [chunk,offset_base]
  | succ r ih =>
    rw [ih, offset_step]
    unfold chunk
    rw [Finset.sum_range_succ]
    ring

lemma chunk_red (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (gen s.sum (counts s)) = (1-X)^(s.sum+1-p) * red p (chunk s p) := by
  have ht : red p (offsetGen s p) = red p (gen s.sum (counts s)) :=
    gen_mod (periodic_counts hp) _
  have hc := congrArg (red p) (chunk_sum s p)
  unfold red at hc ht
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    map_X, Polynomial.map_one, ht] at hc
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero p hx)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, sub_pow_char (p := p) _ _, one_pow, sub_mul, one_mul]
  exact sub_eq_of_eq_add hc

lemma radix_chunk (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (radix s) = (1-X)^(s.sum+1-p) *
      ((1-X)^(p-1) - X^2 * red p (chunk s p)) := by
  have he := chunk_red hp hd
  have hpos := (Fact.out : p.Prime).pos
  unfold red at he ⊢
  simp only [radix, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
    map_X, he]
  rw [mul_sub, ← pow_add, show s.sum+1-p+(p-1) = s.sum by omega, mul_left_comm (X^2)]

end
end Granvik
