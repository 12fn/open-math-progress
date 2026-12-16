import PlainTest

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Filter Topology
open ArithmeticFunction.vonMangoldt
variable [NeZero q] {a₀ : ZMod q}

def poleSum (a₀ : ZMod q) (v : ℝ) := ∑' n : ℕ,residueClass a₀ n/(n:ℝ)^v

theorem pole_eval (ha : IsUnit a₀) (hv : 1<v) :
    poleSum a₀ v = (q.totient:ℝ)⁻¹/(v-1) + (LFunctionResidueClassAux a₀ v).re := by
  have he := eqOn_LFunctionResidueClassAux ha (show (v:ℂ) ∈ {s : ℂ | 1<s.re} from hv)
  have hl : LSeries (fun n => (residueClass a₀ n:ℂ)) v = (poleSum a₀ v:ℂ) := by
    rw [poleSum,Complex.ofReal_tsum,LSeries]
    apply tsum_congr
    intro n
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn.ne',Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast]
  change LFunctionResidueClassAux a₀ v =
    LSeries (fun n => (residueClass a₀ n:ℂ)) v - (q.totient:ℂ)⁻¹/((v:ℂ)-1) at he
  rw [hl,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_sub] at he
  rw [he,Complex.ofReal_re];ring

theorem pole_cont (a₀ : ZMod q) :
    ContinuousWithinAt (fun t : ℝ => (LFunctionResidueClassAux a₀ t).re)
      (Set.Ici 1) 1 := by
  have h : ContinuousOn (fun t : ℝ => LFunctionResidueClassAux a₀ t) (Set.Ici 1) :=
    (continuousOn_LFunctionResidueClassAux a₀).comp Complex.continuous_ofReal.continuousOn
      (fun _ ht => ht)
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (h _ Set.self_mem_Ici)

theorem pole_summable (a₀ : ZMod q) (hv : 1<v) :
    Summable (fun n => residueClass a₀ n/(n:ℝ)^v) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a₀).trans_lt (by exact_mod_cast hv))

end
end A262954.LogMean

