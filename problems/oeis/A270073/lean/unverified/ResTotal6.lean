import ResPower6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

noncomputable def count (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d*bonus d/d

lemma count_eq (N : ℕ) :
    count N=mass N+twist 0 N+twist 1 N+twist 2 N-
      twist 3 N-twist 4 N-twist 5 N-twist 6 N := by
  unfold count mass twist
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold bonus ct;ring

lemma count_bound (hn : 4≤N) : |count N-log N|≤4000 := by
  have hh := mass_estimate (by omega : 0<N)
  rw [count_eq,abs_le]
  have ht := fun k => abs_le.mp (cap k hn)
  constructor <;> linarith only [hh,ht 0,ht 1,ht 2,ht 3,ht 4,ht 5,ht 6]

lemma approx (N : ℕ) : |count N-log N|≤5000 := by
  by_cases hn : 4≤N
  · linarith [count_bound hn]
  have hh : count N=0 ∨ 0≤count N ∧ count N≤100 := by
    right
    have h₁ : ∀ d∈Icc 1 N, 0≤Λ d*bonus d/d ∧ Λ d*bonus d/d≤20 := by
      intro d hd
      have hu : ∀ i : ZMod 24, 0≤ score24 i ∧ score24 i≤8 := by decide +kernel
      have hb : 0≤bonus d ∧ bonus d≤8 := by
        unfold bonus ch
        have he := hu d
        unfold score24 at he
        exact_mod_cast he
      have hq : Λ d≤log d := ArithmeticFunction.vonMangoldt_le_log
      have hd' := mem_Icc.mp hd
      have hp : 0<(d:ℝ) := by exact_mod_cast hd'.1
      have hv := ArithmeticFunction.vonMangoldt_nonneg (n:=d)
      constructor
      · exact div_nonneg (mul_nonneg hv hb.1) hp.le
      rw [div_le_iff₀ hp]
      nlinarith [log_le_sub_one_of_pos hp]
    constructor
    · exact sum_nonneg fun i hi => (h₁ i hi).1
    apply (sum_le_card_nsmul _ _ 20 (fun i hi => (h₁ i hi).2)).trans
    rw [nsmul_eq_mul]
    have : (Icc 1 N).card≤3 := by simp;omega
    linarith [show ((Icc 1 N).card:ℝ)≤3 by exact_mod_cast this]
  have hv : 0≤log N ∧ log N≤3 := by
    rcases Nat.eq_zero_or_pos N with e|e
    · simp [e]
    exact ⟨log_nonneg (by exact_mod_cast e),by
      linarith [log_le_sub_one_of_pos (show 0<(N:ℝ) by positivity),
        show (N:ℝ)≤3 by exact_mod_cast (show N≤3 by omega)]⟩
  rw [abs_le];rcases hh with hh|hh <;> constructor <;> linarith

end FourSquareRefinement.Residue
