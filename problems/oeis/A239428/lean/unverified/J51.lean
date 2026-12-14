import J50
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem width_eq (k : ℕ) : width k = 2^(k*80) := (pow_mul ..).symm

theorem height_lower (hn : 2^23 ≤ n) :
    ∃ x ≤ n, n ≤ 25*(order n+2)^2*height x := by
  have h := Explicit.make_band hn
  refine ⟨Explicit.endpoint n,Explicit.endpoint_le n,h.prime_gap.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact (Nat.sub_le ..).trans (Nat.monotone_primeCounting h.lower_properties.2.1)

theorem width_large (hk : 3 ≤ k) : 2^23 ≤ width k := by
  rw [width_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_bound (hr : r ≤ width k ^ 3) : order (r*width k) ≤ 320*k := by
  have h := Nat.mul_le_mul_right (width k) hr
  rw [← pow_succ,width_eq,← pow_mul,show k*80*(3+1) = 320*k by omega] at h
  unfold order
  rw [width_eq]
  exact (Nat.log_mono_right h).trans (Nat.log_pow (by decide : 1 < 2) _).le

def loss : ℕ := 25*322^2*51000000

theorem marked (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) :
    r ≤ loss*(blocks (width k) 1 r).card := by
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [h]
  have hn := (width_large hk).trans (Nat.le_mul_of_pos_left (width k) h)
  obtain ⟨x,hx,ht⟩ := height_lower hn
  have hi : order (r*width k)+2 ≤ 322*k := by have := scale_bound hr;omega
  have hu := maximum hk hx
  apply le_of_mul_le_mul_right _ (show 0 < width k from by unfold width;positivity)
  calc
    _ ≤ _ := ht
    _ ≤ 25*(322*k)^2*height x := by gcongr
    _ = 25*322^2*(height x*k^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu
    _ = loss*(blocks (width k) 1 r).card*width k := by unfold loss;ring

end
end A239428.Coarse
