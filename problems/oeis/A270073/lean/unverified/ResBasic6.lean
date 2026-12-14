import ResTable6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

noncomputable def ch (k : Fin 7) (n : ℕ) : ℝ := tab k n
noncomputable def P (k : Fin 7) (n : ℕ) : ℝ := pref k n
noncomputable def W (k : Fin 7) (f : ℕ → ℝ) := total (fun n => ch k n*f n)

lemma mult (k : Fin 7) (a b : ℕ) : ch k (a*b)=ch k a*ch k b := by
  simp only [ch,Nat.cast_mul,mul_tab,Int.cast_mul]

lemma P_step (k : Fin 7) (n : ℕ) : P k (n+1)=P k n+ch k (n+1) := by
  simp only [P,ch,Nat.cast_add,Nat.cast_one,step_tab,Int.cast_add]

lemma W_step (k : Fin 7) (n : ℕ) (f : ℕ → ℝ) :
    W k f (n+1)=W k f n+ch k (n+1)*f (n+1) := total_step _ _

lemma size (k : Fin 7) (n : ℕ) : -2≤P k n ∧ P k n≤4 ∧ |ch k n|≤1 := by
  unfold P ch
  exact_mod_cast size_tab k n

lemma start (k : Fin 7) : P k 0=0 ∧ P k 1=1 ∧
    0≤P k 2 ∧ 0≤P k 3 ∧ 0≤P k 4 := by
  unfold P
  push_cast
  exact_mod_cast init k

lemma W_tail (k : Fin 7) (f : ℕ → ℝ) (hm : M≤N)
    (hp : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    |W k f N-W k f M|≤8*f (M+1) := by
  suffices h : |W k f N-W k f M+P k M*f (M+1)-P k N*f (N+1)| ≤
      4*(f (M+1)-f (N+1)) by
    have hb (i : ℕ) (hi : M≤ i) : |P k i*f (i+1)|≤4*f (i+1) := by
      rw [abs_mul,abs_of_nonneg (hp (i+1) (by omega))]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr (by have := size k i;constructor <;> linarith))
        (hp _ (by omega))
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp (hb M le_rfl),abs_le.mp (hb N hm)]
  induction N,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := hd (n+1) (by omega)
    have he := mul_le_mul_of_nonneg_right (size k (n+1)).1 (sub_nonneg.mpr hh)
    have ht := mul_le_mul_of_nonneg_right (size k (n+1)).2.1 (sub_nonneg.mpr hh)
    rw [W_step,abs_le]
    have hw := congrArg (fun v => v*f (n+1)) (P_step k n)
    constructor <;> linarith only [abs_le.mp ih,he,ht,hw,hh]

end FourSquareRefinement.Residue
