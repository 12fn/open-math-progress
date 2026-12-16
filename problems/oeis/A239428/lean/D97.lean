import D96
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale Triple

def jump (n i : ℕ) := 5*F n i ≤ 2*F n (i+1) ∧ 0 < F n (i+1)

theorem iterate (ha : a n ≤ 1) (h : ∀ i ≤ m, ¬jump n i) (hm : 1 ≤ m) :
    F n (m+1)*2^(m-1) ≤ 9*5^(m-1) := by
  have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
  have h₁ : F n 1 ≤ 4 := by
    have := h 0 (by omega)
    unfold jump at this
    norm_num at this
    omega
  induction m, hm using Nat.le_induction with
  | base =>
    have := h 1 (by decide)
    unfold jump at this
    norm_num at this ⊢
    omega
  | succ m hm ih =>
    have hs := ih (fun i hi => h i (by omega))
    have hh : 2*F n (m+1+1) ≤ 5*F n (m+1) := by
      have := h (m+1) le_rfl
      unfold jump at this
      omega
    rw [show m+1-1=m-1+1 by omega,pow_succ 2,pow_succ 5]
    linarith only [Nat.mul_le_mul_right (2^(m-1)) hh,hs]

theorem necessary (hn : 8389969 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, jump n i := by
  have hu : n < 2^(order n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  have hm : 1 ≤ order n := by
    by_contra! h
    rw [show order n=0 by omega] at hu
    omega
  by_contra! h
  exact (strong_top hn hl hu).not_ge (iterate ha h hm)

theorem strict_drop {i : ℕ} (h : jump n i) :
    ∃ z ∈ shell n i, 3*(ordered (z+2^i)).card ≤ 2*(ordered z).card ∧
      0 < (ordered z).card := by
  have hs : F n (i+1) = (∑ z ∈ shell n i, (ordered z).card) + F n i := by
    have hh := Scale.split n i
    unfold count at hh
    exact_mod_cast hh
  have ht : ∑ z ∈ shell n i, (ordered (z+2^i)).card ≤ F n i := by
    have hh := shift_le n i
    unfold count at hh
    exact_mod_cast hh
  obtain ⟨h₁,h₂⟩ := h
  by_contra h
  have hm (z) (hz : z ∈ shell n i) : 2*(ordered z).card ≤ 3*(ordered (z+2^i)).card := by
    by_contra! hh
    exact h ⟨z,hz,by omega,by omega⟩
  have hp : 0 < ∑ z ∈ shell n i, (ordered z).card := by omega
  obtain ⟨z,hz,hh⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
  have he : 2*(ordered z).card < 3*(ordered (z+2^i)).card :=
    lt_of_not_ge fun hc => h ⟨z,hz,hc,hh⟩
  have hc := sum_lt_sum hm ⟨z,hz,he⟩
  rw [← mul_sum,← mul_sum] at hc
  omega

end

end A239428.Explicit
