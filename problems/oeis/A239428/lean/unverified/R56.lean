import R55
namespace A239428.Grid
open A239428.Sift A239428.Residues
open Triple (order depth large)
open Finset

def leftRoot (N p l : ℕ) (a : Bool) :=
  back p ((2*N+rootAt p a)%p) ((l+1)%p)
def rightRoot (N p r : ℕ) (b : Bool) :=
  back p ((2*N+r+1)%p) (rootAt p b)

theorem left_eq {p : ℕ} (hp : 2 < p) (N l : ℕ) (a : Bool) :
    l+1+leftRoot N p l a ≡ 2*N+rootAt p a [MOD p] := by
  unfold Nat.ModEq
  rw [← Nat.mod_add_mod (l+1)]
  exact back_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem right_eq {p : ℕ} (hp : 2 < p) (N r : ℕ) (b : Bool) :
    rootAt p b + rightRoot N p r b ≡ 2*N+r+1 [MOD p] :=
  back_add (Nat.mod_lt _ (by omega)) (rootAt_lt hp b)

theorem left_ne {p l j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel l j)
    (hne : l ≠ j) (N : ℕ) (a : Bool) :
    leftRoot N p l a ≠ leftRoot N p j a := by
  intro he
  have hh := (left_eq hl N l a).trans (left_eq hl N j a).symm
  rw [he] at hh
  exact parallel_ne hp h hne ((hh.add_right_cancel' _).add_right_cancel' _)

theorem right_ne {p r j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel r j)
    (hne : r ≠ j) (N : ℕ) (b : Bool) :
    rightRoot N p r b ≠ rightRoot N p j b := by
  intro he
  have ht := right_eq hl N r b
  rw [he] at ht
  have hh := ht.symm.trans (right_eq hl N j b)
  exact parallel_ne hp h hne (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ hh))

theorem cross_ne {K Y p l r : ℕ} (hk : 8 ≤ K) (hp : p ∈ primes K Y)
    (hc : p ∉ cross l r) (N : ℕ) (a b : Bool) :
    leftRoot N p l a ≠ rightRoot N p r b := by
  have hv : p ∈ pairPrimes K Y (l+r+2) := by
    by_contra hn
    exact hc (omitted_subset hk (by omega : 2 ≤ l+r+2) (mem_sdiff.mpr ⟨hp,hn⟩))
  have hl : 2 < p := by have := (prime_info.mp hp).2.1;omega
  intro he
  have ht := (left_eq hl N l a).add (Nat.ModEq.refl (rootAt p b))
  rw [he,show l+1+rightRoot N p r b + rootAt p b = l+1+(rootAt p b + rightRoot N p r b)
    by omega] at ht
  have hu := ((Nat.ModEq.refl (l+1)).add (right_eq hl N r b)).symm.trans ht
  rw [show l+1+(2*N+r+1)=2*N+(l+r+2) by omega,add_assoc (2*N) (rootAt p a)] at hu
  exact (mem_filter.mp hv).2 a b (Nat.ModEq.add_left_cancel' _ hu)
end A239428.Grid
