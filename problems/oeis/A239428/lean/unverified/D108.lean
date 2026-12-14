import D107
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open A239428.Basis
open Triple (order)

theorem remove_one {x : ℕ} (hx : x ∈ good ((n-53)/4) (n-53)) :
    53 ≤ n-x ∧ 4*((n-x)-53) < 3*(n-53) ∧ defect n ≤ defect (n-x)+1 := by
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have := mem_Ioc.mp hx
  have hh := add_extra hp (defect_spec (by omega : 53 ≤ n-x))
  rw [Nat.sub_add_cancel (by omega)] at hh
  exact ⟨by omega,by omega,defect_le hh⟩

theorem defect_cap {k : ℕ} (hn : 53 ≤ n) (hk : 3^k*(n-53) ≤ 4^k*8389916) :
    defect n ≤ k := by
  induction k generalizing n with
  | zero =>
    simp at hk
    exact defect_le ((zero_extra hn).mpr (Batch.through_pow23 hn (by omega)))
  | succ k ih =>
    by_cases hu : n ≤ 8389969
    · exact (defect_le ((zero_extra hn).mpr (Batch.through_pow23 hn hu))).trans (Nat.zero_le _)
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (abundant (by omega : 2^23 ≤ n-53)))
    obtain ⟨hl,hr,hd⟩ := remove_one hx
    apply hd.trans
    apply Nat.succ_le_succ
    apply ih hl
    rw [pow_succ 3,pow_succ 4] at hk
    linarith only [hk,Nat.mul_le_mul_left (3^k) hr.le]

theorem third_choices (hn : 8389969 < n) (hu : n ≤ 11186607) :
    ∃ T : Finset ℕ, 21*(order (n-53)+2) < T.card ∧ ∀ x ∈ T,
      (n-53) < 4*x ∧ (intervalCount x).Prime ∧ 53 ≤ n-x ∧ 1 < a (n-x) := by
  refine ⟨_,abundant (by omega : 2^23 ≤ n-53),?_⟩
  intro x hx
  obtain ⟨hl,hr,_⟩ := remove_one hx
  have := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨by omega,(mem_filter.mp hx).2,hl,Batch.through_pow23 hl (by omega)⟩

end

end A239428.Explicit
