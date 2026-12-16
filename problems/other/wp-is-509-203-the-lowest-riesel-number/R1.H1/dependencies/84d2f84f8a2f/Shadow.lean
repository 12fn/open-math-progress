import WideCert
namespace RieselBatch

def chooseSeed (k n t : ℕ) : ℕ :=
  let m := (k <<< n) - 1
  advance k n ((1 <<< n)-1) m (n-2-depth n) (ladder m t k 19).1

def residueAt (k n : ℕ) : ℕ :=
  wide k n (chooseSeed k n 3) (depth n)

theorem residueAt_ok {k n : ℕ}
    (hk : 1 ≤ k ∧ k < 509203) (hn : 60 ≤ n)
    (hr : (k*2^(n%2))%3 = 2) (h : residueAt k n = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  unfold residueAt at h
  rw [wide_eq _ _ _ _ (by omega)] at h
  exact cube_ok k n _ hk hn hr h

def eligible (r : ℕ × ℕ) :=
  decide ((1 ≤ r.1 ∧ r.1 < 509203) ∧ 60 ≤ r.2 ∧ (r.1*2^(r.2%2))%3 = 2)

def zeroes : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,n) :: rest => residueAt k n + zeroes rest

theorem zeroes_ok {rows : List (ℕ × ℕ)} (ha : rows.all eligible = true)
    (h : zeroes rows = 0) : ∀ k ∈ rows.map Prod.fst, Success k := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rcases r with ⟨k,n⟩
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [zeroes, Nat.add_eq_zero_iff] at h
    have he := of_decide_eq_true ha.1
    exact extend (residueAt_ok he.1 he.2.1 he.2.2 h.1) (ih ha.2 h.2)

end RieselBatch
#print axioms RieselBatch.zeroes_ok
