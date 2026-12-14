import LocalBalance

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem repeat_K (n d N : ℕ) : ∃ m ≥ N, ∀ j ≤ d, K (m+j) + K n = K (n+j)+K m := by
  let gap := fun j : ℕ => (K (n+j):ℝ)+1-((↑(n+j):ℝ)*α+c₀)
  have hpos (j : ℕ) : 0 < gap j := sub_pos.mpr (Nat.lt_floor_add_one _)
  let S := Finset.range (d+1)
  have hS : S.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  let ε := S.inf' hS gap
  have hε : 0 < ε := by simpa [ε] using (show ∀ i ∈ S, 0 < gap i from fun i _ => hpos i)
  have hj (j : ℕ) (hj : j ≤ d) : ε ≤ gap j := Finset.inf'_le gap (Finset.mem_range.mpr (by omega))
  obtain ⟨q,hq,hf⟩ := visit_open_interval N 0 0 (min ε 1) le_rfl (min_le_right _ _) (lt_min hε zero_lt_one)
  simp only [add_zero] at hf
  have hf' := hf.2.trans_le (min_le_left _ _)
  let l := ⌊(q:ℝ)*α⌋₊
  have hqf : (q:ℝ)*α-(l:ℝ) = Int.fract ((q:ℝ)*α) := by
    dsimp [l]
    simpa only [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) alpha_pos.le),Int.cast_natCast]
      using Int.self_sub_floor ((q:ℝ)*α)
  have he (j : ℕ) (hj' : j≤d) : K ((n+j)+q) = K (n+j) + l := by
    have hlow := phase_add (n+j) q
    have hu := hf'.trans_le (hj j hj')
    dsimp only [gap] at hu
    have hu' : (↑((n+j)+q):ℝ)*α+c₀ < ↑(K (n+j)+l+1) := by
      push_cast at *; linarith
    have hfloor : (K ((n+j)+q):ℝ) ≤ _ := Nat.floor_le (phase_nonneg _)
    exact le_antisymm (by
      have : K ((n+j)+q) < K (n+j)+l+1 := by exact_mod_cast hfloor.trans_lt hu'
      omega) hlow
  refine ⟨n+q,by omega,?_⟩
  intro j hd
  have h0 : K (n+q) = K n + l := by simpa using he 0 (by omega)
  rw [show (n+q)+j = (n+j)+q by omega, he j hd,h0]
  omega

def BlocksRecur : Prop :=
  ∀ n d N : ℕ, ∃ m ≥ N, ∀ j ≤ d, a (m+j)+a n = a (n+j)+a m

theorem main_iff_recurrence : (type_of% @OMA.S_oeis_a244644.main) ↔ BlocksRecur := by
  constructor
  · intro h n d N
    have he (k : ℕ) := (count_eq_iff_good k).mpr (main_iff_all_good.mp h k)
    simpa only [he] using repeat_K n d N
  · intro h
    apply main_iff_lower_increments.mpr
    intro n d
    obtain ⟨m,hm,hc⟩ := h n d d
    have := hc d le_rfl
    have := local_lower_increment m d hm
    omega

end ArchimedesCount
