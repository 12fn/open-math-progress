import J27
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open A239428.Basis (represents)

def Pack (k n : ℕ) := ∃ j ≤ k, represents j n

theorem Pack.grow (h : Pack k n) (hu : k ≤ r) : Pack r n :=
  let ⟨j,hj,he⟩ := h
  ⟨j,hj.trans hu,he⟩

theorem Pack.join (h : Pack k n) (h' : Pack r m) : Pack (k+r) (n+m) :=
  let ⟨i,hi,hx⟩ := h
  let ⟨j,hj,hy⟩ := h'
  ⟨i+j,Nat.add_le_add hi hj,Basis.append hx hy⟩

theorem empty_pack (k : ℕ) : Pack k 0 :=
  ⟨0,Nat.zero_le _,[],rfl,rfl,by simp⟩

theorem single_pack (h : (intervalCount n).Prime) : Pack 1 n :=
  ⟨1,le_rfl,[n],rfl,by simp,by simpa using h⟩

theorem pair_pack (h : 0 < OMA.S_oeis_a239428.a n) : Pack 2 n := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (reps n).card from h)
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  have ht := (mem_Icc.mp hx).2
  have he := (single_pack h₁).join (single_pack h₂)
  rwa [Nat.add_sub_of_le (by omega : x ≤ n)] at he

theorem small_pack (hn : 10 ≤ n) (hu : n ≤ 8389969) : Pack 2 n := by
  apply pair_pack
  rcases lt_or_ge n 53 with h|h
  · exact (initial ⟨n,h⟩).1 hn
  exact Nat.zero_lt_one.trans (Batch.through_pow23 h hu)

theorem can_shift (hn : 10 ≤ n) : ∃ x ≤ n, n < 4*x ∧ Pack 2 x := by
  rcases le_or_gt n 8389969 with h|h
  · exact ⟨n,le_rfl,by omega,small_pack hn h⟩
  obtain ⟨x,hx,hx',hg⟩ := Explicit.summand (show 2^23 ≤ n by omega)
  exact ⟨x,hx',hx,(single_pack hg).grow (by decide)⟩

end
end A239428.Cyclic
