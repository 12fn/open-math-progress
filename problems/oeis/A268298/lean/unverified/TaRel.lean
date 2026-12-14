import TaForce
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_rel_interval {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Z : ℝ in atTop, ∀ A : ℕ, 0<A →
    (∀ n : ℕ, n.Prime → Z<n → (n:ℝ)<(1+δ)*Z → n ∣ A) → Z ≤ C * Real.log A := by
  let d := Real.log (1+δ)/2
  have hd : 0<d := half_pos (Real.log_pos (by linarith))
  obtain ⟨C,hc,hf⟩ := ta_prime_interval hd
  refine ⟨C,hc,?_⟩
  have hl : Tendsto (fun Z => Real.log Z + d) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b-d))] with x hx using by linarith
  filter_upwards [hl.eventually hf,eventually_gt_atTop (0:ℝ)] with Z hZ hz A ha h
  apply hZ Z A hz ha
  intro n hn he
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  have h3 : Z<n := (Real.log_lt_log_iff hz h0).mp (by linarith)
  refine ⟨h3.le,h n hn h3 ?_⟩
  apply (Real.log_lt_log_iff h0 (by positivity)).mp
  rw [Real.log_mul (by positivity) hz.ne']
  unfold d at h1
  linarith

lemma ta_lucas {ℓ d e : ℕ} (hl : ℓ.Prime) (h : d%ℓ<e%ℓ) : ℓ ∣ d.choose e := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=d) (k:=e) (p:=ℓ)
  rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul] at hh
  have h1 := hh.symm.dvd
  rw [sub_zero] at h1
  exact_mod_cast h1
