import Bdiff
namespace OMA.A277312
open Finset Filter ArithmeticFunction

noncomputable def value {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℝ) :=
  LSeries (fun n : ℕ => χ n) (s:ℂ)

noncomputable def termR {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℝ) (n : ℕ) :=
  (((n:ℝ)^(-s) : ℝ):ℂ) * χ n

lemma termR_eq {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    termR χ s = LSeries.term (fun n : ℕ => χ n) (s:ℂ) := by
  funext n
  by_cases hn : n = 0
  · simp [hn,termR,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [termR,LSeries.term_of_ne_zero hn,Real.rpow_neg (Nat.cast_nonneg n),
    Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,
    mul_comm,div_eq_mul_inv]

lemma termR_sum {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    HasSum (termR χ s) (value χ s) := by
  rw [termR_eq χ hs]
  exact (χ.LSeriesSummable_of_one_lt_re (s:=(s:ℂ)) (by simpa using hs)).hasSum

lemma value_bound {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    {s : ℝ} (hs : 1 < s) : ‖value χ s‖ ≤ (l:ℝ) := by
  let f := fun i : ℕ => ((i+1:ℕ):ℝ)^(-s)
  have hf : Antitone f := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij) (by linarith)
  have h := termR_sum χ hs
  have ht := h.summable.comp_injective Nat.succ_injective
  have hb := character_tail hχ 1 hf (fun _ => Real.rpow_nonneg (by positivity) _) ht
  have h0 : termR χ s 0 = 0 := by simp [termR,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [← h.tsum_eq,h.summable.tsum_eq_zero_add,h0,zero_add]
  simpa only [f,zero_add,Nat.cast_one,Real.one_rpow,one_mul,termR] using hb

lemma value_diff {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    {s t : ℝ} (hs : 1 < s) (ht : s ≤ t) :
    ‖value χ s - value χ t‖ ≤ 2*l*(t-s) := by
  have ht' := hs.trans_le ht
  let f (i : ℕ) := ((i+3:ℕ):ℝ)^(-s) - ((i+3:ℕ):ℝ)^(-t)
  let d (i : ℕ) := termR χ s i - termR χ t i
  have hf : Antitone f := by
    intro i j hij
    exact kernel_diff hs ht (by simp) (by simp) (by exact_mod_cast Nat.add_le_add_right hij 3)
  have hn (i : ℕ) : 0 ≤ f i := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (neg_le_neg ht))
  have he (i : ℕ) : d (i+3) = (f i:ℂ)*χ (↑(i+3:ℕ) : ZMod l) := by
    unfold d termR f
    rw [Complex.ofReal_sub,sub_mul]
  have h : HasSum d (value χ s - value χ t) := (termR_sum χ hs).sub (termR_sum χ ht')
  have htail : Summable (fun i : ℕ => d (i+3)) :=
    h.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  simp_rw [he] at htail
  have hb := character_tail hχ 3 hf hn htail
  have h0 : d 0 = 0 := by
    simp [d,termR,Real.zero_rpow (by linarith : -s ≠ 0),Real.zero_rpow (by linarith : -t ≠ 0)]
  have h1 : d 1 = 0 := by simp [d,termR]
  have h2 : ‖d 2‖ ≤ t-s := by
    unfold d termR
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)))
      (χ.norm_le_one _)).trans (kernel_bound hs ht (by norm_num))
  have h3 : f 0 ≤ t-s := kernel_bound hs ht (by norm_num)
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add 3]
  simp only [sum_range_succ,sum_range_zero,h0,h1,zero_add,he]
  refine (norm_add_le ..).trans ((add_le_add h2 hb).trans ?_)
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (NeZero.pos l)
  nlinarith

#print axioms value_bound
#print axioms value_diff
