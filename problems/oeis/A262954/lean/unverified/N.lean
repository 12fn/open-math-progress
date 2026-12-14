import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem p_of_odd {n x u z : ℕ} (ho : Odd u) (hu : 3 ≤ u)
    (he : 8*n+1 = 8*x^4+u^2+8*z^2) : P n x (u/2) := by
  obtain ⟨y,rfl⟩ := ho
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  rw [show (2*y+1)/2 = y by omega]
  exact ⟨by omega,z,.inl (by nlinarith)⟩

theorem two_pair_odd {m x u v z w : ℕ}
    (hu : Odd u) (hv : Odd v) (h : 3 ≤ v) (hne : v < u)
    (he : 8*m+1 = 8*x^4+u^2+8*z^2) (hf : 8*m+1 = 8*x^4+v^2+8*w^2) : 1 < a m := by
  have hs := p_of_odd hu (by omega) he
  have ht := p_of_odd hv h hf
  rw [Nat.odd_iff] at hu hv
  exact (Set.one_lt_ncard (finitePairs m)).mpr
    ⟨(x,u/2),hs,(x,v/2),ht,by simp; omega⟩

theorem rotate_nine {m x u v : ℕ} (hu : Odd u) (hl : 101 ≤ u) (hv : 2*v^2 < u+1)
    (he : 8*m+1 = 8*x^4 + 9*(u^2 + 8*v^2)) : 1 < a m := by
  have h₁ : 8*v+3 ≤ u := by
    by_cases h : v ≤ 10
    · omega
    · nlinarith
  by_cases h : v = 0
  · exact two_pair_odd (u := 3*u) (v := u) (x := x) (z := 0) (w := u)
      ((by decide : Odd 3).mul hu) hu (by omega) (by omega) (by subst v; nlinarith)
      (by subst v; nlinarith)
  · have hs : u-8*v+8*v = u := by omega
    have ht : u-v+v = u := by omega
    rw [Nat.odd_iff] at hu
    refine two_pair_odd (u := u+8*v) (v := u-8*v) (x := x) (z := u-v) (w := u+v)
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega) ?_ ?_
    · zify at he ht ⊢
      linear_combination he - 8*((u:ℤ)-v+↑(u-v : ℕ))*ht
    · zify at he hs ⊢
      linear_combination he - ((u:ℤ)-8*v+↑(u-8*v : ℕ))*hs

theorem greedy_step (f : ℕ → ℕ) (hf : ∀ t, t ≤ f t) {b i : ℕ} (hi : f i ≤ b) :
    ∃ j ≥ i, f j ≤ b ∧ b < f (j+1) := by
  let P : ℕ → Prop := fun j => f j ≤ b
  let : DecidablePred P := fun j => inferInstanceAs (Decidable (f j ≤ b))
  have hib := (hf i).trans hi
  refine ⟨Nat.findGreatest P b, Nat.le_findGreatest (P := P) hib hi,
    Nat.findGreatest_spec (P := P) hib hi,?_⟩
  by_contra! hc
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) ((hf _).trans hc) hc

theorem greedy_odd {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ u d : ℕ, Odd u ∧ 101 ≤ u ∧ 8*n+1 = 9*u^2 + 8*d ∧ 2*d < 9*(u+1) := by
  obtain ⟨j,hj,h₁,h₂⟩ := greedy_step (fun t => 9*(2*t+1)^2)
    (fun t => by nlinarith) (b := 8*n+1) (i := 50) (by norm_num; omega)
  have he : (2*j+1)^2%8 = 1 := by have := square_cases (2*j+1); omega
  refine ⟨2*j+1,(8*n+1-9*(2*j+1)^2)/8,⟨j,rfl⟩,by omega,by omega,?_⟩
  have h₃ : 8*n+1 < 9*(2*j+1)^2 + 36*(2*j+2) := by nlinarith
  omega

theorem greedy_v {u d : ℕ} (hd : 2*d < 9*(u+1)) :
    ∃ v r : ℕ, 2*v^2 < u+1 ∧ d = 9*v^2 + r ∧ r < 18*v+9 := by
  obtain ⟨v,_,h₁,h₂⟩ := greedy_step (fun t => 9*t^2)
    (fun t => by nlinarith) (b := d) (i := 0) (by simp)
  have h₃ : d < 9*v^2+18*v+9 := by nlinarith
  exact ⟨v,d-9*v^2,by omega,by omega,by omega⟩

theorem final_gap {r H : ℕ} (hh : 1 ≤ H) (hr : r < 27*H^4) :
    ∃ x : ℕ, x^4 ≤ r ∧ r < x^4 + 108*H^3 := by
  obtain ⟨x,_,h₁,h₂⟩ := greedy_step (fun t => t^4) (Nat.le_self_pow (by decide))
    (b := r) (i := 0) (by simp)
  have hx : x < 3*H := by
    by_contra! h
    have hh' := Nat.pow_le_pow_left h 4
    rw [mul_pow] at hh'
    norm_num at hh'
    omega
  refine ⟨x,h₁,lt_of_lt_of_le h₂ ?_⟩
  have hx' : x+1 ≤ 3*H := by omega
  have hp : (x+1)^4 ≤ x^4 + 4*(x+1)^3 := by nlinarith
  exact hp.trans (by nlinarith [Nat.pow_le_pow_left hx' 3])

theorem gap_bound_large {n H : ℕ} (hn : 1000000 ≤ n) (hh : n ≤ H^16) :
    ∃ m ≤ n, 1 < a m ∧ n < m + 108*H^3 := by
  obtain ⟨u,d,ho,hl,he,hd⟩ := greedy_odd hn
  obtain ⟨v,r,hv,hv',hr⟩ := greedy_v hd
  have hu : u ≤ H^8 := by
    by_contra! e
    have he' := Nat.pow_le_pow_left e.le 2
    rw [← pow_mul] at he'
    norm_num at he'
    omega
  have hv₁ : v ≤ H^4 := by
    by_contra! e
    have he' := Nat.pow_le_pow_left e.le 2
    rw [← pow_mul] at he'
    norm_num at he'
    omega
  have hh₀ : 1 ≤ H := by by_contra! h; interval_cases H; norm_num at hh; omega
  have hh₁ := Nat.le_self_pow (n := 4) (by decide) H
  obtain ⟨x,hx,hx'⟩ := final_gap (r := r) hh₀ (by omega)
  refine ⟨n-r+x^4,by omega,rotate_nine (x := x) ho hl hv ?_,by omega⟩
  omega
#print axioms gap_bound_large
