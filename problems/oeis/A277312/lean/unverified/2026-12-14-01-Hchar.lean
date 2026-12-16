import Ggap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma char_log_upper {l : ℕ} [NeZero l] (hl : l.Prime) {s : ℝ} (hs : 1 < s) :
    ∑ χ : DirichletCharacter ℂ l, Real.log ‖value χ s‖ ≤
      Real.log (1+1/(s-1)) + ((l-1:ℕ):ℝ) * Real.log l := by
  classical
  let S := univ.erase (1 : DirichletCharacter ℂ l)
  have hcard : (S.card:ℝ) ≤ (↑(l-1:ℕ):ℝ) := by
    have hh := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ l
    rw [Nat.card_eq_fintype_card,Nat.totient_prime hl] at hh
    exact_mod_cast ((card_le_univ S).trans_eq hh)
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
  refine add_le_add (Real.log_le_log (value_pos _ hs) (value_trivial _ hs)) ?_
  refine (sum_le_sum (s:=S) (g:=fun _ => Real.log l) fun χ hχ =>
    Real.log_le_log (value_pos _ hs) (value_bound (mem_erase.mp hχ).1 hs)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (log_nat_nonneg _)

lemma char_ap {X l : ℕ} (hl : l.Prime) {s : ℝ} (hs : 1 < s) :
    ((l-1:ℕ):ℝ) * (∑ q ∈ apPrimes X l, (q:ℝ)^(-s)) ≤
      Real.log (1+1/(s-1)) + ((l-1:ℕ):ℝ) * Real.log l := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  let f := fun (χ : DirichletCharacter ℂ l) (n : ℕ) => (χ n).re * logcoeff s n
  have hh := hasSum_sum (s:=univ) (f:=f) (a:=fun χ => Real.log ‖value χ s‖)
    (fun χ _ => log_value χ hs)
  have he (n : ℕ) : (∑ χ, f χ n) =
      (if (n : ZMod l) = 1 then ((l-1:ℕ):ℝ) else 0) * logcoeff s n := by
    unfold f
    rw [← sum_mul,← Complex.re_sum,DirichletCharacter.sum_characters_eq ℂ (n : ZMod l),
      Nat.totient_prime hl]
    split <;> simp
  have h0 (n : ℕ) : 0 ≤ ∑ χ, f χ n := by
    rw [he]
    exact mul_nonneg (by split <;> positivity) (logcoeff_nn _ _)
  refine le_trans ?_ (char_log_upper hl hs)
  rw [← hh.tsum_eq]
  refine le_trans ?_ (hh.summable.sum_le_tsum (apPrimes X l) (fun n _ => h0 n))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl ?_)
  intro q hq
  obtain ⟨hp,hd⟩ := mem_filter.mp hq
  have hp := (Nat.mem_primesLE.mp hp).2
  have heq : (q : ZMod l) = 1 := by
    rw [show (1 : ZMod l) = ((1 : ℕ) : ZMod l) by simp,ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hd).symm
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [he,if_pos heq,logcoeff,vonMangoldt_apply_prime hp,div_self hlq.ne',one_mul]
#print axioms char_ap

end OMA.A277312
