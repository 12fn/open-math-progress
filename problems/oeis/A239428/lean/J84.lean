import J83
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem binary :
    ∀ᶠ X : ℕ in atTop, ∀ M > 0, 2^134*(order X+1)^4*M ≤ X →
      X ≤ 2^148*(1+order M+order (order X))^2*(goodTotals X M).card := by
  filter_upwards [lower_family,Triple.order_tends.eventually (eventually_ge_atTop 24),
    eventually_gt_atTop 0] with X ht hx hn
  intro M hM hm
  have h₁ : 23 ≤ scale X M := by unfold scale exponent;omega
  have h₂ : 2*2^scale X M ≤ X := by
    rw [← pow_succ']
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide) (by change scale X M+1 ≤ order X;unfold scale;omega)
  have h₃ : order (2^scale X M) = scale X M := Nat.log_pow (by decide : 1 < 2) _
  have he := ht M (2^scale X M) hM (Nat.pow_le_pow_right (by decide) h₁) h₂
    (by rw [h₃]; exact exp_at_scale hx hm)
  rw [h₃] at he
  refine he.trans (Nat.mul_le_mul_right _ ?_)
  have hu : scale X M+2 ≤ 256*(1+order M+order (order X)) := by
    unfold scale exponent
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans (le_of_eq (by ring))

theorem fixed (hm : 0 < M) :
    ∀ᶠ X : ℕ in atTop,
      X ≤ 2^150*(order (order X)+1)^2*(goodTotals X M).card := by
  have he : ∀ t ≥ 200, 2^134*(t+1)^4*t ≤ 2^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      have ha : (t+1+1)^4*(t+1) ≤ 2*((t+1)^4*t) := by
        obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
        ring_nf
        gcongr <;> first | decide | omega
      rw [pow_succ 2 t]
      linarith only [Nat.mul_le_mul_left (2^134) ha,ih]
  filter_upwards [binary,Triple.order_tends.eventually (eventually_ge_atTop 200),
    Triple.order_tends.eventually (eventually_ge_atTop M),eventually_gt_atTop 0] with X ht hx hM hn
  have hu := (Nat.mul_le_mul_left (2^134*(order X+1)^4) hM).trans
    ((he _ hx).trans (Nat.pow_log_le_self 2 hn.ne'))
  refine (ht M hm hu).trans (Nat.mul_le_mul_right _ ?_)
  have ha : order M ≤ order (order X) := Nat.log_mono_right hM
  have hb : 1+order M+order (order X) ≤ 2*(order (order X)+1) := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)).trans (le_of_eq (by ring))

end
end A239428.Partial
