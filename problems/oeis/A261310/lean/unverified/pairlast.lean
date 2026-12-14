
namespace ZeroSpacing.Cycle
open OMA.S_oeis_a261310

theorem pair_remainder {b n i j : ℕ} (h : Cycle b n) (lo : b < i) (ij : i < j)
    (hi : j < n) :
    g i*g j ≤ X n*(11*(X b-g i-g j)+10) := by
  have hp := h.decrease (i := b+1) (j := i) (by omega) lo (by omega)
  rw [reset h.pos h.start] at hp
  have hmid := h.decrease (i := i+1) (j := j) (by omega) ij hi.le
  have hu := h.advance lo (ij.trans hi)
  have hv := h.advance (lo.trans ij) hi
  have hh := (h.size lo (ij.trans hi).le).1
  apply (h.separation lo ij hi).trans
  apply Nat.mul_le_mul
  · unfold X; omega
  · unfold H X at *
    omega

end ZeroSpacing.Cycle
