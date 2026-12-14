import R54
namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

def parallel (i j : ℕ) := (i-j).primeFactors ∪ (j-i).primeFactors

theorem parallel_ne {p i j : ℕ} (hp : p.Prime) (h : p ∉ parallel i j)
    (hne : i ≠ j) : ¬ (i ≡ j [MOD p]) := by
  intro he
  rcases lt_or_gt_of_ne hne with h₀|h₀
  · exact h (mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he,by omega⟩))
  · exact h (mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he.symm,by omega⟩))

theorem parallel_size {N i j : ℕ} (hn : 0 < N) (hi : i ≤ 2*N) (hj : j ≤ 2*N) :
    (parallel i j).card ≤ 2*(order N+1) := by
  have aux (d : ℕ) (hd : d ≤ 2*N) : d.primeFactors.card ≤ order N+1 := by
    rcases Nat.eq_zero_or_pos d with h|h
    · simp [h]
    have ht := (primes_card_log h).trans (Nat.log_mono_right hd)
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) hn.ne'] at ht
    exact ht
  exact (card_union_le ..).trans ((Nat.add_le_add (aux (i-j) (by omega))
    (aux (j-i) (by omega))).trans (by omega))

def cross (l r : ℕ) := (discriminant (l+r+2)).primeFactors

theorem cross_size {N l r : ℕ} (hn : 0 < N) (hl : l ≤ 2*N) (hr : r ≤ 2*N) :
    (cross l r).card ≤ 3*(order N+5) :=
  (primes_card_log (discr_pos (show 2 ≤ l+r+2 by omega))).trans
    ((Nat.log_mono_right (Triple.disc_mono (show l+r+2 ≤ 2*(4*N) by omega))).trans
      (Triple.disc_log _))

def banned (i j : Cell) :=
  parallel i.1 j.1 ∪ parallel i.2 j.2 ∪ cross i.1 i.2 ∪
    cross i.1 j.2 ∪ cross j.1 i.2 ∪ cross j.1 j.2

def allowed (N : ℕ) (i j : Cell) :=
  primes (large (order N)) (depth (order N)) \ banned i j

theorem few {N : ℕ} {i j : Cell} (hk : 1600 ≤ order N)
    (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    8*(primes (large (order N)) (depth (order N)) \ allowed N i j).card ≤ large (order N) := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have ht : primes (large (order N)) (depth (order N)) \ allowed N i j ⊆ banned i j := by
    intro p hp
    simp only [allowed,mem_sdiff] at hp
    tauto
  have hh : (banned i j).card ≤ 2*(order N+1)+2*(order N+1)+3*(order N+5)+
      3*(order N+5)+3*(order N+5)+3*(order N+5) := by
    unfold banned
    repeat' first | exact parallel_size hn (by omega) (by omega)
                  | exact cross_size hn (by omega) (by omega)
                  | apply le_trans (card_union_le ..); apply Nat.add_le_add
  have := (card_le_card ht).trans hh
  unfold large at *
  omega
end A239428.Grid
