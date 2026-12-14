import Mathlib
namespace A284024Work

theorem bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b := by
  cases h0 : f false <;> cases h1 : f true <;> cases b <;> simp [h0,h1]

def drive (f : ℕ → Bool → Bool) (t : ℕ) : ℕ → Bool → Bool
  | 0 => id
  | n+1 => fun b => f (t+n) (drive f t n b)

theorem drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
    drive f t (m+n) b = drive f (t+m) n (drive f t m b) := by
  induction n with
  | zero => simp [drive]
  | succ n ih => simp only [Nat.add_succ,drive,ih,Nat.add_assoc]

theorem drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (t n : ℕ) (ht : T ≤ t) (b : Bool) :
    drive f (t+P) n b = drive f t n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drive,ih]
    rw [show t+P+n=(t+n)+P by omega, hf (t+n) (by omega)]

theorem drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (t n : ℕ) : drive f t n (x t) = x (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [drive,ih,Nat.add_succ,hx]

theorem driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (n : ℕ) (hn : T+P ≤ n) :
    x (n+2*P) = x n := by
  let t := n-P
  have ht : T ≤ t := by dsimp [t]; omega
  have hnt : n=t+P := by dsimp [t]; omega
  let g := drive f t P
  have h1 (b : Bool) : drive f (t+P) P b = g b := drive_periodic f T P hf t P ht b
  have h2 (b : Bool) : drive f (t+P+P) P b = g b := by
    rw [drive_periodic f T P hf (t+P) P (by omega), h1]
  have h3 : drive f t (P+P+P) (x t) = g (g (g (x t))) := by
    rw [drive_add f t (P+P) P, drive_add f t P P]
    rw [show t+(P+P)=t+P+P by omega, h2,h1]
  calc
    x (n+2*P) = x (t+(P+P+P)) := by congr 1; omega
    _ = drive f t (P+P+P) (x t) := (drive_sequence f x hx t _).symm
    _ = g (g (g (x t))) := h3
    _ = g (x t) := bool_map_cube g (x t)
    _ = x (t+P) := drive_sequence f x hx t P
    _ = x n := by rw [← hnt]

#print axioms driven_eventual_period
end A284024Work
