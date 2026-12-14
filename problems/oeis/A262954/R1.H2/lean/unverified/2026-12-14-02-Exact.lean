import Factor
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {n x : ℕ}

def edge (t : ℕ) : ℤ :=
  if t=t.sqrt^2 ∨ t=8*(t/8).sqrt^2 then 1 else 0

theorem edge_equiv (t : ℕ) : edge t = 1 ↔ 0 ∈ rows t := by
  have hs (u : ℕ) : (u^2).sqrt=u :=
    (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self u) (by decide)⟩).symm
  simp only [edge,rows,Set.mem_ofPred_eq,zero_mul,Nat.zero_div,zero_add]
  constructor
  · intro h
    split at h
    · rename_i e
      rcases e with he|he
      · exact ⟨_,.inl he.symm⟩
      · exact ⟨_,.inr he.symm⟩
    · contradiction
  · rintro ⟨z,rfl|rfl⟩
    · simp [hs]
    · rw [Nat.mul_div_cancel_left _ (by decide),hs,if_pos (Or.inr rfl)]

noncomputable def mass (r : ℕ) := euler (s 1) r + 2*euler (s 2) r + euler d r
noncomputable def weight (t : ℕ) := mass (8*t+1) - 4*edge t

theorem weight_eq (hx : x^4<n) :
    weight (n-x^4) = 4*((atX n x).ncard:ℤ) := by
  have hh : (8*(n-x^4)+1)%8=1 := by omega
  have ho : (8*(n-x^4)+1)%2=1 := by omega
  unfold weight mass
  rw [← delta_formula hh,← sigma_formula ho,← sigma_formula ho,delta]
  have h := rows_formula (n-x^4)
  have he := rows_atX hx
  have he' := edge_equiv (n-x^4)
  have hval (t : ℕ) : edge t = 0 ∨ edge t = 1 := by unfold edge; split <;> simp
  have := hval (n-x^4)
  split at he
  · rename_i ht; have := he'.mpr ht; omega
  · rename_i ht; have := mt he'.mp ht; omega

def indices (n : ℕ) := (range n).filter (fun x => x^4<n)

theorem index_iff : x ∈ indices n ↔ x^4<n := by
  simp only [indices,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => lt_of_le_of_lt (Nat.le_self_pow (by decide) x) h)

theorem atX_sum (n : ℕ) : ∑ x ∈ indices n, (atX n x).ncard = OMA.S_oeis_a262954.a n := by
  simp_rw [atX_card]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  · exact (Set.ncard_eq_toFinset_card _ _).symm
  · rintro ⟨x,y⟩ h
    obtain ⟨hy,z,hz⟩ : P n x y := (finitePairs n).mem_toFinset.mp h
    apply index_iff.mpr
    have : 2 ≤ y*(y+1) := by nlinarith
    change x^4<n
    omega

theorem exact_sum (n : ℕ) : ∑ x ∈ indices n, weight (n-x^4) = 4*(OMA.S_oeis_a262954.a n:ℤ) := by
  rw [← atX_sum, Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun _ hx => weight_eq (index_iff.mp hx))

theorem test (hn : 51334 < n) :
    GoalAt n ↔ 8 ≤ ∑ x ∈ indices n, weight (n-x^4) := by
  rw [exact_sum]
  have h : n ∉ exceptions := by
    simp only [exceptions,mem_insert,mem_singleton]
    omega
  constructor
  · rintro ⟨h₀,h₁⟩
    specialize h₀ (by omega)
    have := mt h₁ h
    omega
  · intro ht
    exact ⟨fun _ => by omega,fun _ => by omega⟩

end A262954.Twist
