import StageD
namespace RieselBatch

theorem fast_add (k n x a b : ℕ) :
    fast k n x (a+b) = fast k n (fast k n x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, fast, ih] <;> rfl

def start (k n t : ℕ) := (ladder (k*2^n-1) t k 19).1

def samples (k n B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, s =>
    let y := fast k n s B
    y :: samples k n B j y

def sample (k n t : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => start k n t
  | j+1 => l[j]?.getD 0

def Track (k n t B : ℕ) (l : List ℕ) (j : ℕ) : Prop :=
  fast k n (start k n t) (j*B) = sample k n t l j

theorem track_zero {k n t B l} : Track k n t B l 0 := by
  rw [Track, Nat.zero_mul]
  rfl

theorem track_step {k n t B l j} (h : Track k n t B l j)
    (e : fast k n (sample k n t l j) B = sample k n t l (j+1)) :
    Track k n t B l (j+1) := by
  unfold Track at *
  rw [Nat.succ_mul, fast_add, h, e]

theorem certified (k n t B : ℕ) (l : List ℕ) (j : ℕ)
    (h : Track k n t B l j)
    (e : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧ j*B ≤ n-2 ∧
        fast k n (sample k n t l j) (n-2-j*B) = 0) : Success k := by
  apply large_ok k n t e.1 e.2.1
  unfold Track at h
  change fast k n (start k n t) (n-2) = 0
  rw [← Nat.add_sub_of_le e.2.2.1, fast_add, h, e.2.2.2]

end RieselBatch
#print axioms RieselBatch.certified
