import Segments
namespace RieselBatch

def need (n : ℕ) := n/2+9

theorem short_ok (k n s : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 21 ≤ n)
    (h : fast k n s (need n) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, loop_prime _ _ _ (by omega) ?_ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · have hpow : k*2^n ≤ (2^(need n+1))^2 := by
      rw [← pow_mul]
      calc
        _ ≤ 2^19*2^n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by unfold need; omega)
    exact lt_of_lt_of_le (by omega : k*2^n-1 < k*2^n)
      (hpow.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2))

/-- A candidate generator. No property of this function is needed by the proof. -/
def advance (k n mask m : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | j+1, y =>
    let z := y*y + (m-2)
    let a := z >>> n
    let x := (z &&& mask) + ((a%k) <<< n) + a/k
    advance k n mask m j (if x < m then x else x-m)

def guesses (k n B j t : ℕ) : List ℕ :=
  let gen := advance k n (2^n-1) (k*2^n-1)
  let s := gen (n-2-need n) (start k n t)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

def atIndex (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def Chain (k n B : ℕ) (l : List ℕ) (i : ℕ) : Prop :=
  fast k n (atIndex l 0) (i*B) = atIndex l i

theorem first_point {k n B l} : Chain k n B l 0 := by
  rw [Chain, Nat.zero_mul]
  rfl

theorem next_point {k n B l i} (h : Chain k n B l i)
    (e : fast k n (atIndex l i) B = atIndex l (i+1)) :
    Chain k n B l (i+1) := by
  unfold Chain at *
  rw [Nat.succ_mul, fast_add, h, e]

theorem prove_row (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧ i*B ≤ need n ∧
        fast k n (atIndex l i) (need n-i*B) = 0) : Success k := by
  apply short_ok k n (atIndex l 0) e.1 e.2.1
  unfold Chain at h
  rw [← Nat.add_sub_of_le e.2.2.1, fast_add, h, e.2.2.2]

end RieselBatch
#print axioms RieselBatch.prove_row
