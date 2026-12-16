import WeightSign4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def alt (f : ℕ → ℝ) (n : ℕ) := total (fun i => chi i*f i) n

lemma alt_step (f : ℕ → ℝ) (n : ℕ) : alt f (n+1)=alt f n+chi (n+1)*f (n+1) :=
  total_step _ _

lemma alt_signed (f : ℕ → ℝ) (h : M≤N)
    (h0 : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    0≤phase M*(alt f N-alt f M) ∧ phase M*(alt f N-alt f M)≤f (M+1) := by
  induction h using Nat.decreasingInduction with
  | self => simpa using h0 (N+1) (by omega)
  | of_succ m h ih =>
    have hn := ih (fun n h => h0 n (by omega)) (fun n h => hd n (by omega))
    rw [alt_step] at hn
    have hm := hd (m+1) (by omega)
    rcases phase_step m with ⟨he,hz⟩|⟨he,hz⟩
    · rw [hz,zero_mul,add_zero,← he] at hn
      exact ⟨hn.1,hn.2.trans hm⟩
    rw [hz,show phase (m+1)= -phase m by linarith] at hn
    have hu := congrArg (fun t => t*f (m+1)) (phase_sq m)
    constructor <;> linarith only [hn.1,hn.2,hm,hu]

lemma alt_bound (f : ℕ → ℝ) (h : M≤N)
    (h0 : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    |alt f N-alt f M|≤f (M+1) := by
  have hh := alt_signed f h h0 hd
  simpa only [abs_mul,phase_abs,one_mul] using (abs_of_nonneg hh.1).trans_le hh.2

noncomputable def coeff (d : ℕ) := chi d/d
noncomputable def partialChi (N : ℕ) := total coeff N

lemma partial_alt (N : ℕ) : partialChi N=alt (fun d => 1/d) N := by
  simp [partialChi,alt,total,coeff,div_eq_mul_inv]

lemma tail (h : M≤N) : |partialChi N-partialChi M|≤1/((M:ℝ)+1) := by
  rw [partial_alt,partial_alt,show (M:ℝ)+1=↑(M+1) by push_cast; rfl]
  apply alt_bound (fun d => 1/d) h
  · intros; positivity
  intro n hn
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast Nat.le_succ n)


end FourSquareRefinement.Weight
