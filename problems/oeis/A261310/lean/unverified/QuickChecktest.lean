import Sparse
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def neighbours (a : List ℕ) (s : ℕ) : List ℕ :=
  a.filter (fun r => (r-1) % (Nat.gcd r s) == 0)

def seconds (a : List ℕ) (s t : ℕ) : List ℕ :=
  (neighbours a s).filter (fun r => (r-1+(s-1)) % (Nat.gcd r t) == 0)

def options (a : List ℕ) : List ℕ → List ℕ
  | [] => a
  | [s] => neighbours a s
  | s::t::_ => seconds a s t

theorem options_complete {a l : List ℕ} {r : ℕ} (hr : r ∈ a) (hf : fits r (r-1) l = true) :
    r ∈ options a l := by
  cases l with
  | nil => exact hr
  | cons s l =>
    simp only [fits,Bool.and_eq_true] at hf
    have hs : r ∈ neighbours a s := List.mem_filter.mpr ⟨hr,hf.1⟩
    cases l with
    | nil => exact hs
    | cons t l =>
      have ht := hf.2
      rw [fits,Bool.and_eq_true] at ht
      exact List.mem_filter.mpr ⟨hs, ht.1⟩

def quick (a : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k+1, l => (options a l).all (fun r => !(fits r (r-1) l) || quick a k (r::l))

theorem quick_valid {a l : List ℕ} {k : ℕ} (hq : quick a k l = true) :
    prune a k l = true := by
  induction k generalizing l with
  | zero => contradiction
  | succ k ih =>
    rw [quick] at hq
    rw [prune]
    apply List.all_eq_true.mpr
    intro r hr
    by_cases hf : fits r (r-1) l = true
    · have hx := List.all_eq_true.mp hq _ (options_complete hr hf)
      simp [hf] at hx ⊢
      exact ih hx
    · simp [hf]

end ZeroSpacing

