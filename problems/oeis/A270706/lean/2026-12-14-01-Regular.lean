import Child
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid

theorem regular_sieve {E : Finset ℕ} {t H J R D : ℕ} (X : ℕ) (ht : 1 < t)
    (hH : 10000000 ≤ H) (hD : R*(t^(3*H))^240 ≤ D)
    (he : ∀ n ∈ E, Regular t H J n) (B : ℕ) (hB : 7 ≤ B) (hJ : B < t^J)
    (i : ℕ) (hi : 2 ≤ i) (hh : i ≤ 435) : Claim E X D R B i := by
  induction B using Nat.strong_induction_on generalizing i with
  | h B ih =>
    by_cases hs : B ≤ t^(3*H) ∨ i = 435
    · exact start E X ht hD hi hh hB hs
    have hh' : i < 435 := by omega
    obtain ⟨b,h7,hb,hl,hθ⟩ := slice ht hH (by omega : t^(3*H) < B) hJ hi hh'
    intro d hd hdR hc5 hc hz up
    by_cases hn : up = false ∧ lower i = scale
    · rw [hn.1,loss_base hn.2,mul_one]
      exact trivial_lower ..

    obtain ⟨hstep,hlo⟩ := recurse hi hh' up hn
    have hmain := ih b hb h7 (hb.trans hJ) (i+1) (by omega) hh' d hd hdR hc5
      (fun q hq => hc _ (small_mono hb.le hq)) (hl.trans hz) up
    have hchild (p : ℕ) (hbp : b ≤ p) (hp : p+1 ∈ small B) :
        drift (!up) E X D (d*(p+1)) p ≤ mass E X (d*(p+1)) p * loss (!up) (lag i) := by
      by_cases h : 42 ≤ i
      · have hpB := (small_spec.mp hp).1
        obtain ⟨h1,h2,_⟩ := lag_bounds h hh'
        exact child _ h hh' hp hd hdR hc5 hc hz
          (ih p hpB (by omega) (by omega) _ h1 h2)
      have e : up = true := by
        cases up
        · exact False.elim (hn ⟨rfl,((checked hi hh').2.1.resolve_right (by omega))⟩)
        · rfl
      rw [hlo (by omega),mul_one,e,Bool.not_true]
      exact trivial_lower ..
    exact Grid.propagate (mass_nn E X d b) (loss_nn ..) (loss_nn ..)
      (mass_drop hb.le (fun n hn => hθ _ (he _ hn)))
      (walk hb.le hc hchild) hmain hstep

theorem main_term {E : Finset ℕ} {t H J R D B : ℕ} (X : ℕ) (ht : 1 < t)
    (hH : 10000000 ≤ H) (hD : R*(t^(3*H))^240 ≤ D)
    (he : ∀ n ∈ E, Regular t H J n) (hB : 7 ≤ B) (hJ : B < t^J)
    (hR : 0 < R) (hb : B^42 ≤ R^40) :
    mass E X 1 B ≤ 10*(C E X 1 (primes B) + total E X (D*5)) := by
  have hz := Real.log_le_log (by positivity : (0:ℝ)<↑(B^42:ℕ)) (Nat.cast_le (α := ℝ) |>.mpr hb)
  simp only [Nat.cast_pow,Real.log_pow] at hz
  have hs := regular_sieve X ht hH hD he B hB hJ 42 (by decide) (by decide) 1
    (by decide) hR (by decide) (fun _ _ => Nat.coprime_one_left _) (by
      simpa [show idx 42 = 42 by decide] using hz) false
  simp only [drift,Bool.false_eq_true,if_false] at hs
  have h0 := mass_nn E X 1 B
  have h1 : charge E X (D*5) 1 (primes B) ≤ total E X (D*5) :=
    charge_total (adm5 (small_admissible B)) .. 
  linarith [mul_le_mul_of_nonneg_left loss_low h0]

end
end A270706.Level
