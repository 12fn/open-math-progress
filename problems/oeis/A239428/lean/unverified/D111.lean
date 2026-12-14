import D110
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem grade_step {i c d k C v g b : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000)
    (hk : k ≤ 988) (hc : Batch.Verified i c) (ht : recordAt i c d k C v = true)
    (h : b ≤ i ∧ g ≤ (good b i).card) :
    b ≤ i+128*k ∧ g+v ≤ (good b (i+128*k)).card := by
  have hh := count_next hi hu hk (g:=(good 0 i).card) ⟨hc,le_rfl⟩ ht
  have he := hh.2
  have hb := h.1.trans (Nat.le_add_right i (128*k))
  rw [good_split h.1,good_split hb] at he
  exact ⟨hb,by omega⟩

def group (n : ℕ) := good (n/4) n

theorem order_le (h : m ≤ n) : order m ≤ order n := Nat.log_mono_right h

theorem group_le (hm : 2^23 ≤ m) (h : m ≤ n) :
    m ≤ 25*(order n+2)^2*(group m).card := by
  refine (quarter hm).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (order_le h) 2) 2

end A239428.Frequent
