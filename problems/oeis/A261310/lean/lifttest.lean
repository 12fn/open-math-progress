import Mathlib
namespace OMA.S_oeis_a261310

/-- The sequence A261310: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (10 * n + 9)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (10 * n + 9) : ℤ))
end OMA.S_oeis_a261310
namespace ZeroSpacing

structure Prior (c v r d : ℕ) : Prop where
  nontriv : 1 < r
  divisor : r ∣ c-10
  val : r ∣ v+d
  room : 11*(v+d)+r+20 ≤ c
  exact_gcd : (v+d+r).gcd (c+10*(r-1)) = r
  clear_run : ∀ q, 1 < q → q ∣ c → d+v%q < q

def Trace (c v : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ r d, Prior c v r d ∧ Trace (c+10*(r-1)) (v+d+r) k


namespace Test
def ok : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _,_,[] => true
  | c,v,(r,d)::l =>
    decide (1 < r ∧ r ∣ c-10 ∧ r ∣ v+d ∧ 11*(v+d)+r+20 ≤ c ∧
      (v+d+r).gcd (c+10*(r-1)) = r ∧ (d = 0 ∨ d = 1 ∧ (v+1).Coprime c)) &&
    ok (c+10*(r-1)) (v+d+r) l

theorem sound (c v : ℕ) (l : List (ℕ × ℕ)) (h : ok c v l) : Trace c v l.length := by
  induction l generalizing c v with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨r,d⟩ := p
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr,hd,hv,hroom,hg,hc⟩,ht⟩ := h
    rw [List.length_cons, Trace]
    refine ⟨r,d,⟨hr,hd,hv,hroom,hg,?_⟩,ih _ _ ht⟩
    intro q hq hqc
    have hrem := Nat.mod_lt v (show 0 < q by omega)
    rcases hc with rfl | ⟨rfl,hc⟩
    · omega
    by_contra! hh
    have hdv : q ∣ v+1 := Nat.dvd_of_mod_eq_zero (by
      rw [← Nat.mod_add_mod, show v%q+1 = q by omega, Nat.mod_self])
    have := Nat.dvd_gcd hdv hqc
    rw [hc.gcd_eq_one] at this
    have := Nat.eq_one_of_dvd_one this
    omega

#print axioms ZeroSpacing.Test.sound
