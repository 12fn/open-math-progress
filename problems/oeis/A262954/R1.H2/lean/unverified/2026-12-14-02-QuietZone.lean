import PrimeCover

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

variable {K C E F : ℕ}

theorem packet_light (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hd : ¬disturbance n Z k) (hu : 0<u) (hu' : u≤1) (hx : minimumRate Z k≤u^(2*k))
    (hr : r≤2*k) :
    fuel n (packetPrimes Z k r) < u*(4*↑(2*k+25:ℕ)) := by
  let S := packetPrimes Z k r
  rcases S.eq_empty_or_nonempty with he|he
  · change fuel n S < _
    rw [he,fuel,sum_empty]
    positivity
  let P := S.min' he
  let Q := S.max' he
  have hp : P∈S := min'_mem _ _
  have hq : Q∈S := max'_mem _ _
  have hg : Cluster S Z P Q :=
    ⟨(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
      fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2,
      fun p hx => ⟨min'_le _ _ hx,le_max' _ _ hx⟩⟩
  have hq' := (hg.prime _ hq).pos
  have hl := hg.reaches e h.index hq' (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.2
  have ht := (channel.light e h hf hd hl).trans_le (hx.trans (pow_le_pow_of_le_one hu.le hu' hr))
  rw [← div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge fun hv => ht.not_ge (pow_le_pow_left₀ hu.le hv r)

theorem small_surplus (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hd : ¬disturbance n Z k) (hu : 0<u) (hu' : u≤1) (hx : minimumRate Z k≤u^(2*k)) :
    fuel n (lowerPrimes Z) ≤ 8*k*(2*k+25)*u := by
  apply (lower_fuel (by have := e.lo;omega) h.index n).trans
  apply (sum_le_sum (fun i hi => (packet_light e h hf hd hu hu' hx
    (show i+1≤2*k from mem_range.mp hi)).le)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  ring

def noRise (k Z : ℕ) (u : ℝ) :=
    minimumRate Z k ≤ u^(2*k) ∧ 2*k*(160*12^(2*k+9)+1:ℝ)≤log Z

theorem full_zone (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hu : 0<u) (hu' : u≤1) (hx : noRise k Z u) :
    disturbance n Z k ∨ (n∈exceptions Z k ∧ scarce n Z k ∧
      fuel n (fixed Z k)< minimumRate Z k ∧ fuel n (lowerPrimes Z) ≤ 8*k*(2*k+25)*u) := by
  by_cases hd : disturbance n Z k
  · exact .inl hd
  obtain ⟨ha,hb,hc⟩ := (forced_bands e h hf hx.2).resolve_left hd
  exact .inr ⟨ha,hb,hc,small_surplus e h hf hd hu hu' hx.1⟩

end
end A262954.LogMean

