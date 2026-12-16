import Supply
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma tau_available (a : ℕ) : ∀ᶠ t : ℕ in atTop, Tau (t^a) t := by
  filter_upwards [Fourier.scaled_tau a] with t h
  have hh : Smooth.tauMax (t^a) ≤ t := by exact_mod_cast h
  intro d hd
  apply le_trans _ hh
  apply Finset.le_sup (f := fun n : ℕ => n.divisors.card)
  rw [mem_range,Nat.lt_succ_iff]
  have h1 : t^a ≤ (t^a)^3 := Nat.le_self_pow (by decide) _
  rw [G]
  apply (mem_Icc.mp hd).2.trans
  apply h1.trans
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (Nat.le_mul_of_pos_right _ (by omega))

lemma log_room (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ Q : ℕ, 0 < Q → Q ≤ t^a → 1+log Q ≤ t := by
  filter_upwards [scaled_log (1+a) 1,eventually_ge_atTop 7] with t h ht
  intro Q hQ h1
  have he := Real.log_le_log (by positivity : (0:ℝ)<Q) (Nat.cast_le (α := ℝ) |>.mpr h1)
  rw [Nat.cast_pow,Real.log_pow] at he
  rw [pow_one] at h
  linarith [log_large ht]

lemma compare {Q t V X : ℕ} {E : Finset ℕ} (hq : 0 < Q) (ht : Tau (Q^2) t)
    (he : E ⊆ range (Q^4)) (hlog : 1+log Q ≤ t) (hl : 144 ≤ t)
    (h : E.card*(V:ℝ) ≤ total E X Q) :
    E.card*V^4 ≤ Q^6*t^21 := by
  by_cases h0 : E.card = 0
  · simp [h0]
  have h1 := (pow_le_pow_left₀ (by positivity) h 4).trans (discrepancy hq ht he X)
  have hr : (144:ℝ) ≤ t := by exact_mod_cast hl
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
  rw [←Nat.cast_le (α := ℝ)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (E.card:ℝ)^3)
  push_cast
  apply le_trans (le_trans (le_of_eq (by ring)) h1)
  apply le_trans _ (le_of_eq (show (t:ℝ)*Q^6*t^16*E.card^3*t^4 = _ by ring))
  gcongr

lemma compare_power {Q t X H : ℕ} {E : Finset ℕ} (ht : 144 ≤ t) (hH : 10000000 ≤ H)
    (hq : 0 < Q) (hQ : Q ≤ t^(106000*H+1)) (hτ : Tau (t^((106000*H+1)*2)) t)
    (he : E ⊆ range (Q^4)) (hlog : 1+log Q ≤ t)
    (h : E.card*(↑(t^(100000*H-2):ℕ):ℝ) ≤ total E X Q) :
    E.card ≤ t^(249800*H+2) := by
  have h2 : Tau (Q^2) t := fun d hd =>
    hτ _ (Icc_subset_Icc le_rfl (by rw [pow_mul];exact Nat.pow_le_pow_left hQ 2) hd)
  have h3 := compare hq h2 he hlog ht h
  have hp : 0 < t := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t^(100000*H-2))^4)
  apply h3.trans
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 6)).trans
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right hp (by omega)

end
end A270706.Level
