import batches
import series
import growth
import implication

open OMA.S_oeis_a234429
namespace A234429

theorem verified_prefix (k : ℕ) (hk : k≤530) : a (k+4) = 10+3*k :=
  (prefix_values 1600 certified_through_1600 (by decide)).2.2.2 k (by omega)

theorem verified_recurrence (n : ℕ) (hlo : 5<n) (hhi : n≤534) :
    (a n : ℤ)=2*(a (n-1):ℤ)-(a (n-2):ℤ) := by
  let k := n-6
  have h0 := verified_prefix k (by dsimp [k]; omega)
  have h1 := verified_prefix (k+1) (by dsimp [k]; omega)
  have h2 := verified_prefix (k+2) (by dsimp [k]; omega)
  rw [show n=k+2+4 by dsimp [k]; omega,show k+2+4-1=k+1+4 by omega,
    show k+2+4-2=k+4 by omega,h0,h1,h2]
  omega

theorem main_iff_arbitrarily_long_prefixes :
    (type_of% @OMA.S_oeis_a234429.main) ↔ ∀ b : ℕ, ∃ k≥b, a (k+4) = 10+3*k := by
  constructor
  · intro h b
    exact ⟨b,le_rfl,(prefix_values (10+3*b)
      (fun s hs _ hm => every_admissible h hs hm) (by omega)).2.2.2 b le_rfl⟩
  · intro h
    apply main_of_coverage
    intro s hs hm
    let b := (s-10)/3
    obtain ⟨k,hk,he⟩ := h b
    have hl := tail_lower_bound b
    have hle := excess_monotone hk
    change a (b+4)-(10+3*b) ≤ a (k+4)-(10+3*k) at hle
    rw [he,Nat.sub_self] at hle
    have hmem := Nat.nth_mem_of_infinite term_set_infinite (b+3)
    change IsTerm (a (b+4)) at hmem
    have hv : s=10+3*b := by dsimp [b]; omega
    rw [show a (b+4)=s by omega] at hmem
    exact hmem
end A234429
