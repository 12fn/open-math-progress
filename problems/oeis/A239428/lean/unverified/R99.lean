import R98
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem long_desert :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n > N, ∀ k ≤ n/2, (intervalCount (n-k)).Prime →
      order n*order (order n) ≤ B*k := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨M,hM⟩ := eventually_atTop.mp first_size
  refine ⟨32*D,?_⟩
  intro N
  obtain ⟨g,ho,hg,hn,hm⟩ := ((order_tends.eventually (eventually_ge_atTop 1600)).and
    ((eventually_ge_atTop 2).and ((eventually_gt_atTop N).and (eventually_ge_atTop M)))).exists
  obtain ⟨n,hu,he,hf⟩ := first_hit (wheel (g+1)+(g+1))
  have hs := (hM n (by omega)).2
  rw [he] at hs
  have hh := wheel_bound hg (by omega : 1 ≤ order g) hs
  refine ⟨n,by omega,?_⟩
  intro k hk hp
  have hl : intervalCount (n-k) ≤ wheel (g+1)+(g+1) := by
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,he]
    · exact (hf (n-k) (by omega)).le
  have h₁ : intervalCount (n-k)+g ≤ intervalCount n := by
    rw [he]
    by_contra! h
    exact composite (by omega) hl hp
  exact hh.trans ((Nat.mul_le_mul_left 32 (hD _ _ _ ho hk h₁)).trans_eq
    (mul_assoc _ _ _).symm)

theorem no_log_witness (C : ℕ) :
    ∀ N : ℕ, ∃ n > N, ∀ k ∈ reps n, C*order n < k := by
  obtain ⟨B,hB⟩ := long_desert
  have ht := (order_tends.comp order_tends).eventually (eventually_gt_atTop (B*C))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.and (order_tends.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨n,hn,hh⟩ := hB (M+N)
  obtain ⟨ho,hp⟩ := hM n (by omega)
  change B*C < order (order n) at ho
  refine ⟨n,by omega,?_⟩
  intro k hk
  obtain ⟨hi,_,h⟩ := mem_filter.mp hk
  have he := hh k (mem_Icc.mp hi).2 h
  by_contra! h
  linarith only [he,Nat.mul_le_mul_left B h,Nat.mul_lt_mul_of_pos_left ho hp]
end A239428.Search
#print axioms A239428.Search.no_log_witness
