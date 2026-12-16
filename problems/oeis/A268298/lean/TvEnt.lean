import TvArch
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_entropy {R k p q t : ℕ} (hr : 256≤R) (ht : t=3^(k+1)) (e : TvBig R k p q) :
    |entDiff p q 1 t| ≤ 4*Real.log (2*(R:ℝ)^4) := by
  obtain ⟨ht9,htR,hq,_,_⟩ := tv_big hr ht e
  have hp := e.large
  have ho := e.ord
  have hp0 := e.prime.pos
  have hq0 := e.prime'.pos
  have ht0 : 0<t := by omega
  have h := semi_variable (k:=k) e.prime e.prime' (by omega) (by omega) ho
  have hh : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  rw [←ht,e.sol,sub_self,G_F e.prime.one_lt (by nlinarith),G_swap (t*p),
    G_F (by omega : 1<t*p) hq,G_swap t,G_F (by omega : 1<t) (by nlinarith),
    F_odd _ (e.prime.odd_of_ne_two (by omega)),F_odd _ (hh.mul (e.prime.odd_of_ne_two (by omega))),F_odd _ hh] at h
  have hx : t*p*q=p*(t*q) := by ring
  have hy : t*p*q=t*(p*q) := by ring
  have hm : mag (t*p*q) p = mag (t*p*q) (t*p)+mag (t*p*q) t := by
    rw [mag_prod hp0 hx,mag_prod ht0 hy,mag_prod (by omega : 0<t*p) rfl];omega
  have h0 : 18*p^2≤t*p*q := by
    calc
      _ ≤ (t*p)*(t*p) := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_right p ht9) (Nat.mul_le_mul_right p ht9)]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h1 := mag_total_four hp0 h0
  have h2 := single_le_sum (f:=mag (t*p*q)) (fun i _ => Nat.zero_le _)
    (show t ∈ Finset.Ico 1 p from Finset.mem_Ico.mpr ⟨ht0,by omega⟩)
  have h3 : 0<t*p*q := by positivity
  have ha : p<t*q := by nlinarith
  have hb : t*p<q := by omega
  have h4 := ent_rate_cmp hp0 ha (by omega : 0<t*p) hb hx rfl (by
    nlinarith [Nat.mul_le_mul_right (mag (t*p*q) (t*p)) h3])
  have h5 := ent_rate_cmp (by omega : 0<t*p) hb hp0 ha rfl hx (by
    nlinarith [Nat.mul_le_mul_right (mag (t*p*q) p) h3])
  have h6 := Real.log_le_log (by positivity : (0:ℝ)<2*↑(t*p*q:ℕ))
    (show 2*↑(t*p*q:ℕ) ≤ (2:ℝ)*R^4 by rw [ht];exact_mod_cast Nat.mul_le_mul_left 2 e.size)
  simp only [entDiff,mul_one,Nat.cast_mul] at h4 h5 h6 ⊢
  rw [mul_comm (q:ℝ) t,mul_comm (p:ℝ) t]
  exact abs_le.mpr ⟨by linarith only [h5,h6],by linarith only [h4,h6]⟩
