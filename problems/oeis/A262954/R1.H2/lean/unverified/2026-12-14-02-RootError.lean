import SharpLower
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

def rootCharge (n q : ℕ) : ℝ := ∑ e ∈ q.divisors, ((blocked n e).card:ℝ)
theorem rootCharge_nn (n q : ℕ) : 0≤rootCharge n q := sum_nonneg fun _ _ => by positivity

theorem trace_piece (hq : 0<q) (ht : r≤q) (n : ℕ) :
    |∑ x ∈ range r, trace n q x| ≤ rootCharge n q := by
  have hr : ‖traceR (range r) n q‖ ≤ q*rootCharge n q := by
    rw [trace_eq _ n hq,rootCharge,mul_sum]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun e he => ?_
    have hd := (Nat.mem_divisors.mp he).1
    have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
    rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    apply le_trans (mul_le_of_le_one_left (by positivity) hm)
    have hh : rootsOn (range r) n e ⊆ rootsOn (range q) n e :=
      filter_subset_filter _ (range_mono ht)
    have hc : (rootsOn (range q) n e).card = q/e*(blocked n e).card := by
      exact_mod_cast roots_period hq hd n
    have hn := Nat.mul_le_mul_left e (card_le_card hh)
    rw [hc,← mul_assoc,Nat.mul_div_cancel' hd] at hn
    exact_mod_cast hn
  rw [show (∑ x ∈ range r, trace n q x) = Moment.mass r q n from rfl,Moment.mass_eq,abs_mul]
  apply (mul_le_mul (Mesh.kernel_abs hq) ((Complex.abs_re_le_norm _).trans hr) (abs_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by rw [one_div,inv_mul_cancel_left₀ (by positivity)])

theorem trace_tight (hq : 0<q) (H n : ℕ) :
    |(∑ x ∈ range H, trace n q x) - H * stepB n q| ≤ 2 * rootCharge n q := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases hh : H≤q
    · have hb := trace_piece hq le_rfl n
      rw [Arc.trace_mean hq n,abs_mul,Nat.abs_cast] at hb
      apply (abs_sub ..).trans
      rw [abs_mul,Nat.abs_cast,two_mul]
      exact add_le_add (trace_piece hq hh n) ((mul_le_mul_of_nonneg_right
        (show (H:ℝ)≤q by exact_mod_cast hh) (abs_nonneg _)).trans hb)
    have he : (∑ x ∈ range H, trace n q x)-H*stepB n q =
        (∑ x ∈ range (H-q), trace n q x)-↑(H-q:ℕ)*stepB n q := by
      have h₁ := sum_range_add (trace n q) (H-q) q
      rw [Nat.sub_add_cancel (by omega),Arc.trace_period hq n] at h₁
      rw [h₁,Nat.cast_sub (by omega),stepB]
      ring
    rw [he]
    exact ih _ (by omega)

end
end A262954.Window
