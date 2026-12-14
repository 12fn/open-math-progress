import Ashift
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma cutoff_interval {N T : ℕ} (h : cutoff N ≤ T) :
    ∃ n, N ≤ n ∧ cutoff n ≤ T ∧ T < cutoff (n+1) := by
  have hx := (cutoff_top.eventually (eventually_gt_atTop T)).exists
  obtain ⟨k,hk⟩ := hx
  have ex : ∃ k, T < cutoff k := ⟨k,hk⟩
  have hl := Nat.find_spec ex
  have hN : N < Nat.find ex := lt_of_not_ge fun hb => hl.not_ge ((cutoff_mono hb).trans h)
  refine ⟨Nat.find ex-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]⟩
  exact le_of_not_gt (Nat.find_min ex (by omega))

noncomputable def back (T : ℕ) :=
  Real.log T - Real.log (Real.log T) - Real.log (Real.log (Real.log T))

lemma back_target {n T : ℕ} (hn : 3 ≤ n) (h : cutoff n ≤ T) (ht : T < cutoff (n+1)) :
    back T ≤ target n + 30 := by
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) < n := by linarith
  have hn0 := Real.log_pos hn1
  have hn2 : (1:ℝ) ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9]
  have hpos : 0 < cutoff n := Nat.mul_pos (by omega) (by positivity)
  have hlow := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < cutoff n)
    (by exact_mod_cast h : (cutoff n:ℝ) ≤ T)
  have hu : T ≤ 4 * (n * 2^n) := by
    unfold cutoff at ht
    rw [pow_succ] at ht
    have hh := Nat.mul_le_mul_right (2^n) (show n+1 ≤ 2*n by omega)
    nlinarith
  have hu' := Real.log_le_log (show (0:ℝ) < T by exact_mod_cast hpos.trans_le h)
    (by exact_mod_cast hu : (T:ℝ) ≤ 4 * ((n:ℝ)*2^n))
  unfold cutoff at hlow
  push_cast at hlow
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlow
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hu'
  have hb : (n:ℝ) ≤ 2 * Real.log T := by nlinarith [Real.log_two_gt_d9]
  have hl : 0 < Real.log T := by linarith
  have hc := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hl.ne'] at hc
  have hd : Real.log n ≤ 2 * Real.log (Real.log T) := by
    have haux : 2 ≤ Real.log T := by nlinarith [Real.log_two_gt_d9]
    linarith [Real.log_le_log (by norm_num) haux]
  have he := Real.log_le_log hn0 hd
  have he' : 0 < Real.log (Real.log T) := by linarith
  rw [Real.log_mul (by positivity) he'.ne'] at he
  unfold back target
  rw [Real.log_mul (by positivity) hn0.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20),Real.log_two_lt_d9]

theorem lower_uniform (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ back T + C < mass S := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_shift (C+30))
  filter_upwards [eventually_ge_atTop (cutoff (N+3))] with T ht
  obtain ⟨n,hn,h,h'⟩ := cutoff_interval ht
  obtain ⟨S,hi,hp,hm⟩ := hN n (by omega)
  exact ⟨S,hi,fun p hq => (hp p hq).trans h,by
    linarith only [hm,back_target (by omega : 3 ≤ n) h h']⟩

#print axioms lower_uniform
