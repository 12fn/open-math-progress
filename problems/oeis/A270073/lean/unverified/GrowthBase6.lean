import ResLocal6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


noncomputable def norm (h : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun i => |h i|,by simp⟩

structure Data (X : ℕ) (f h r : ArithmeticFunction ℝ) extends Model X f h r where
  abs_bound : ∀ i, |r i|≤2*Λ i
  lower : ∀ i≤X, Λ i*Residue.bonus i≤4*r i

theorem production {p : ℕ} [Fact p.Prime] (hx : X<p) (he : excludes p X)
    (ht : Residue.extra p X) :
    ∃ h, Data X (probe p false) h (diff p false) := by
  have hh : ∃ h, Model X (probe p false) h (diff p false) := by
    apply model_of (probe_one _) (probe_mul _)
    intro d hd;rw [← diff_val]
    exact (pair hx he hd).1 _
  obtain ⟨h,hm⟩ := hh
  refine ⟨h,hm,?_,fun _ hd => Residue.local_bound hx ht he hd⟩
  intro i
  rw [diff_val,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  exact (abs_sub _ _).trans (by linarith [RationalSum.bounded_probe (p:=p) false i,chi_abs i])

lemma log_div (hn : 1≤ i) (hi : i≤N) :
    log N-log i-1≤log (N/i:ℕ) ∧ log (N/i:ℕ)≤log N-log i := by
  have hp : 0<N/i := Nat.div_pos hi hn
  have ha : 0<(i:ℝ) := by positivity
  have hb : 0<((N/i:ℕ):ℝ) := by positivity
  have hc : 0<(N:ℝ) := by exact_mod_cast hn.trans hi
  have hu := log_le_log (mul_pos hb ha)
    (show ((N/i:ℕ):ℝ)*i≤N by exact_mod_cast Nat.div_mul_le_self N i)
  have he := log_le_log hc (show (N:ℝ)≤2*(N/i:ℕ)*i by
    nlinarith [fl_lt N hn,show (1:ℝ)≤(N/i:ℕ) by exact_mod_cast hp])
  rw [log_mul hb.ne' ha.ne'] at hu
  rw [log_mul (by positivity) ha.ne',log_mul (by norm_num) hb.ne'] at he
  constructor <;> linarith [log_two_lt_d9]

end FourSquareRefinement.Growth
