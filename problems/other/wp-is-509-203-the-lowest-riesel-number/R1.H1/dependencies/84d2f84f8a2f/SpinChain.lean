import SpinEq
namespace RieselBatch

def spinMarkers (k n B j initial : ℕ) : List ℕ :=
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (turns k n B x)
  go j initial

def spinSeed (k n x : ℕ) :=
  turns k n (depth n-finalDepth n) ((x <<< n)%((k <<< n)-1))

def SpinChain (k n B : ℕ) (l : List ℕ) (i : ℕ) : Prop :=
  fast k n (scaled k n (atIndex l 0)) (i*B) = scaled k n (atIndex l i)

theorem spin_first {k n B l} : SpinChain k n B l 0 := by
  rw [SpinChain, Nat.zero_mul]
  rfl

theorem spin_step {k n B l i} (h : SpinChain k n B l i)
    (e : 3 ≤ k ∧ spin k n (atIndex l i) B = atIndex l (i+1)) :
    SpinChain k n B l (i+1) := by
  unfold SpinChain at *
  rw [Nat.succ_mul, fast_add, h, spin_eq _ _ _ _ e.1, e.2]

theorem spin_append {k n j y B l i}
    (h : Reach k n j (scaled k n y)) (hc : SpinChain k n B l i) (hy : atIndex l 0 = y) :
    Reach k n (j+i*B) (scaled k n (atIndex l i)) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,by rw [fast_add,hs,← hy]; exact hc⟩

end RieselBatch
#print axioms RieselBatch.spin_first
#print axioms RieselBatch.spin_step
#print axioms RieselBatch.spin_append
