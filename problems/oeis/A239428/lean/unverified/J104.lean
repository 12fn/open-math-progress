import J103
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def expense (Y H k M : ℕ) := 2*k^3*tax Y (allowance H k) M

theorem Setup.afford (h : Setup N H Y k Z) (hm : M ≤ k) :
    2^130*expense Y H k M*H ≤ Y := by
  let D := allowance H k
  have hk := h.basic.1
  have hr : Translates.rank k ≤ k :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 160)).trans h.rank)
  have hd : 1 ≤ D := Nat.succ_pos _
  have hc : M+Translates.rank k*D ≤ 2*k*D := by
    have := Nat.le_mul_of_pos_right k hd
    have ha := Nat.mul_le_mul_right D hr
    rw [mul_assoc];omega
  have he : D*k^7 ≤ 2*H^3 := by
    unfold D allowance
    rw [Nat.succ_mul]
    have ht := Nat.div_mul_le_self (H^3) (k^7)
    have hu := ((Nat.pow_le_pow_right hk (by decide : 7 ≤ 20)).trans h.ample).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) H)
    omega
  unfold expense tax
  rw [h.level,h.wide]
  apply le_of_mul_le_mul_right _ (show 0 < k by omega)
  calc
    _ ≤ 2^130*(2*k^3*(128*k^2*(2*k*D)))*H*k := by
      unfold D at *
      gcongr
    _ = 2^139*(D*k^7)*H := by ring
    _ ≤ _ := Nat.mul_le_mul_right H (Nat.mul_le_mul_left _ he)
    _ = H^4*2^140 := by ring
    _ ≤ H^4*k := Nat.mul_le_mul_left _ (by have := h.big;omega)

variable {f : ℕ → ℕ}

theorem local_bound (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (q M : ℕ) :
    (piece f N H J k q).card*H ≤ expense (J*H) H k M * H +
      factor (J*H)*(Asymmetric.hits (J*H) (q*(J*H)) M).card := by
  have hp := h.basic
  have hy : 0 < J*H := by omega
  have hj := Nat.pos_of_mul_pos_right hy
  have hu : 2*(J*H) ≤ N := by have := h.hi;omega
  by_cases hs : ∀ i ∈ colors k, (mono f N H J k q i).card ≤ tax (J*H) (allowance H k) M
  · have ht := (pieces f N H J k q).trans (sum_le_card_nsmul _ _ _ hs)
    rw [smul_eq_mul,colors_card] at ht
    exact (Nat.mul_le_mul_right H ht).trans (Nat.le_add_right ..)
  push Not at hs
  obtain ⟨i,hi,ht⟩ := hs
  rw [← translated_card hf hj] at ht
  have hc : Chosen (translated f N H J k q i) (J*H) (q*(J*H)) :=
    fun x hx => selected hf hj (by omega) hu q _ (translated_sub hx)
  have hh := clean_limit hy (by rw [h.level];exact h.rank) he hc (Nat.succ_pos _ : 0 < allowance H k)
    (translated_sparse hf hj hi) ht
  exact ((Nat.mul_le_mul_right H ((card_le_card piece_sub).trans (batch_le hj))).trans hh).trans
    (Nat.le_add_left ..)

end
end A239428.Thin
