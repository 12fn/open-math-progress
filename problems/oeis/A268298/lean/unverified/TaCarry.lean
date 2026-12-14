import TaRel
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_carry {ℓ d e a b : ℕ} (hl : ℓ.Prime) (hl' : 10<ℓ)
    (hd : (a:ℝ) ≤ d/(ℓ:ℝ)) (hd' : d/(ℓ:ℝ) < a+1/10)
    (he : (b:ℝ)+1/5 ≤ e/(ℓ:ℝ)) (he' : e/(ℓ:ℝ)<b+1) :
    ℓ ∣ d.choose (e-1) := by
  have hh : (0:ℝ)<ℓ := Nat.cast_pos.mpr hl.pos
  rw [le_div_iff₀ hh] at hd he
  rw [div_lt_iff₀ hh] at hd' he'
  have h1 : a*ℓ ≤ d := by exact_mod_cast hd
  have h2 : 10*d < 10*(a*ℓ)+ℓ := by
    exact_mod_cast (show (10:ℝ)*d < 10*(a*ℓ)+ℓ by linarith)
  have h3 : 5*(b*ℓ)+ℓ ≤ 5*e := by
    exact_mod_cast (show (5:ℝ)*(b*ℓ)+ℓ ≤ 5*e by linarith)
  have h4 : e<b*ℓ+ℓ := by exact_mod_cast (show (e:ℝ)<b*(ℓ:ℝ)+ℓ by linarith)
  have hm : d%ℓ=d-a*ℓ := by
    conv_lhs => rw [show d=d-a*ℓ+a*ℓ by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : d-a*ℓ<ℓ)]
  have hn : (e-1)%ℓ=e-1-b*ℓ := by
    conv_lhs => rw [show e-1=e-1-b*ℓ+b*ℓ by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : e-1-b*ℓ<ℓ)]
  apply ta_lucas hl
  omega
