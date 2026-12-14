import ResMass6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

lemma cap (k : Fin 7) (hN : 4≤N) : |twist k N|≤570 := by
  have he : |twist k N*val k N-total (fun i => log i*ct k i) N|≤48 := by
    rw [twist,← Weight.sum_div (ct k) (ct_mul k),sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh : ∑ d ∈ Icc 1 N, 8*(Λ d/N)≤48 := by
      rw [← mul_sum,← Finset.sum_div]
      have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      linarith only [(div_le_iff₀ hn).mpr (psi_bound N)]
    apply le_trans _ hh
    apply sum_le_sum
    intro d hd
    rw [← mul_sub]
    exact error k (by omega) (mem_Icc.mp hd).1
  have ht := abs_sub_abs_le_abs_sub (twist k N*val k N) (total (fun i => log i*ct k i) N)
  have hh := low k hN
  rw [abs_mul,abs_of_nonneg (show 0≤val k N by linarith)] at ht
  nlinarith only [he,ht,weighted k hN,mul_le_mul_of_nonneg_left hh (abs_nonneg (twist k N))]

noncomputable def bonus (n : ℕ) :=
  1+ch 0 n+ch 1 n+ch 2 n-ch 3 n-ch 4 n-ch 5 n-ch 6 n

def score24 (a : ZMod 24) :=
  1+tab 0 a+tab 1 a+tab 2 a-tab 3 a-tab 4 a-tab 5 a-tab 6 a

lemma cases24 : ∀ a : ZMod 24, score24 a=0 ∨ (a.val=7 ∧ score24 a=8) ∨
    (a.val=15) ∨ (a.val%2=0 ∧ score24 a≤2) := by decide +kernel

lemma bonus_cases (d : ℕ) : bonus d=0 ∨ (d%24=7 ∧ bonus d=8) ∨
    d%24=15 ∨ (d%2=0 ∧ bonus d≤2) := by
  have h := cases24 d
  rw [ZMod.val_natCast,Nat.mod_mod_of_dvd d (by decide : 2 ∣ 24)] at h
  unfold bonus ch
  unfold score24 at h
  exact_mod_cast h

end FourSquareRefinement.Residue
