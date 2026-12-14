import EndRatio
open Finset OMA.S_oeis_a268298
namespace A268298

lemma end_terms {K u v : ℕ} (hk : K=8 ∨ K=16)
    (hu : 0 < u) (hv : u ≤ v) (ho : Odd v) (hb : 4*v ≤ K*u) :
    G (K*v) u + G v (K*u) ≤ 0 := by
  have hk0 : 2 ≤ K := by omega
  have hk1 : K^K ≤ 3*(K-1)^K := by rcases hk with rfl|rfl <;> decide
  have hi := end_ratio hk0 hk1 hu hv hb
  have hv1 : 1 < v ∨ v=1 := by omega
  have hp := Nat.mul_le_mul_left K hv
  rw [G_swap v]
  rcases hv1 with hv1|rfl
  · rw [G_F hv1 (by omega),F_odd _ ho]
    rcases eq_or_lt_of_le (show 1 ≤ u from hu) with hu|hu
    · rw [← hu,G_unit (by omega)];omega
    · rw [G_F hu (by omega)]
      have := F_upper (K*v) u
      omega
  · rw [show u=1 by omega];omega

lemma strict_slope {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    (4*a-b+1)*(4*b-a+5)^4 < b*(4*b+4)^4 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hab
  rw [← Nat.cast_lt (α := ℤ),← sub_pos]
  push_cast [Nat.cast_sub (by omega : b ≤ 4*a), Nat.cast_sub (by omega : a ≤ 4*b)]
  rw [hv,hu]
  push_cast
  ring_nf
  positivity
