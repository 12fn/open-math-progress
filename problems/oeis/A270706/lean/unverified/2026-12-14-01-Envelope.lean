import Mertens
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def F (A w L : ℝ) := 10^10*w^9*(w+A)/L^10

lemma F_pos {A w L : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L) :
    0 ≤ F A w L := by unfold F; positivity

lemma F_mono {A w u L : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L) (hu : w ≤ u) :
    F A w L ≤ F A u L := by
  have : 0 < u := by linarith
  unfold F
  gcongr

lemma F_initial {A w N : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hn : 1 ≤ N) :
    A ≤ N*F A w (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(10:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (10:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/10)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have hh : 1+log N ≤ t*10 := by linarith
  have h1 := pow_le_pow_left₀ hl'.le hh 10
  rw [mul_pow,show t^10=N from ht] at h1
  rw [F,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h1 ha).trans
  rw [mul_comm A,←mul_assoc N,←mul_assoc N,mul_assoc (N * 10^10)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_add_of_nonneg_left (by linarith : 0 ≤ w) : A ≤ w+A).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw))

lemma F_short {A w L : ℝ} (ha : 0 ≤ A) (hl : 0 < L) (hw : 1 ≤ w)
    (h : L ≤ 10*w) : 1 ≤ F A w L := by
  rw [F,le_div_iff₀ (by positivity),one_mul]
  apply (pow_le_pow_left₀ hl.le h 10).trans
  rw [mul_pow,pow_succ w 9,←mul_assoc]
  gcongr
  linarith

lemma F_long {A w L d : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hd : 0 ≤ d)
    (h : 10*d < L) : F A w (L-d) ≤ 3*F A w L := by
  have h1 : 0 < L := by linarith
  have h2 : 0 < L-d := by linarith
  rw [F,F,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc (3:ℝ),mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := pow_le_pow_left₀ h1.le (show L ≤ 10/9*(L-d) by linarith) 10
  rw [mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma F_grow {A w u L p : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L)
    (hp : 100 ≤ p) (h : w*(1+19/(10*p)) ≤ u) :
    (1+17/p)*F A w L ≤ F A u L := by
  have hp0 : 0 < p := by linarith
  have hi : 1+17/p ≤ (1+19/(10*p))^9 := by
    have hj := one_add_mul_le_pow (a := 19/(10*p)) (by
      have : (0:ℝ) < 19/(10*p) := by positivity
      linarith) 9
    apply le_trans _ hj
    push_cast;field_simp;linarith
  have hu : w ≤ u := (le_mul_of_one_le_right (by linarith) (by
    have : (0:ℝ) < 19/(10*p) := by positivity
    linarith)).trans h
  have hu0 : 0 < u := by linarith
  rw [F,F,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←mul_assoc,←mul_assoc,mul_comm _ ((10:ℝ)^10),mul_assoc ((10:ℝ)^10)]
  apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ w^9)).trans
  rw [←mul_pow]
  gcongr


lemma factor {f g t p : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hp : 100 ≤ p) (h : (1+17/p)*f ≤ g) :
    (1+3*t)*f ≤ (1-t)*g ∧ (1 ≤ g → 1+f ≤ (1-t)*(1+g)) := by
  have hp0 : 0 < p := by linarith
  have ht4 : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have hh : t ≤ 1/25 := by nlinarith
  have hi : 4*t ≤ (1-t)*(17/p) := by
    rw [←mul_div_assoc,le_div_iff₀ hp0]
    linarith
  have h1 : (1+3*t)*f ≤ (1-t)*g := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hf
  refine ⟨h1,fun hg => ?_⟩
  by_cases hn : 1/2 ≤ f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-t by linarith)]

lemma density_min (n : ℕ) {s : Finset ℕ} (hs : admissible s) :
    1 ≤ 5^s.card*density n s := by
  rw [density,←prod_const,←prod_mul_distrib]
  refine one_le_prod ?_
  intro p hp
  have hb := roots_bound (n := n) (hs p hp).1 (hs p hp).2
  have h1 : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast hb
  have h2 : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).2
  have h3 : (0:ℝ) < p := by linarith
  field_simp;linarith


lemma initial_sieve {B n X M a : ℕ} (hM : 0 < M) (hX : M ≤ X)
    (hc : ∀ p ∈ small B, M.Coprime p)
    {A : ℝ} (ha : (25:ℝ)^(small B).card ≤ A) :
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * F A (W B) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  apply (sieve_estimate n X _ (small_admissible _) M a hM hc).trans
  have h1 := density_min n (small_admissible B)
  have h2 := ha.trans (F_initial ((by positivity : (0:ℝ) ≤ 25^(small B).card).trans ha)
    (W_pos B) hn)
  rw [mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (density_pos (small_admissible B) n).le)
  rw [show (25:ℝ)=5*5 by norm_num,mul_pow,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h1

lemma growth {p : ℕ} (hp : Inert (p+1)) (hl : 4000 ≤ log (↑(p+1:ℕ))) :
    W p*(1+19/(10*(↑(p+1:ℕ):ℝ))) ≤ W (p+1) := by
  have hb := (W_mono (Nat.le_succ p)).trans (W_bds (Nat.succ_pos p)).2
  rw [jump hp,mul_add,mul_one]
  gcongr
  field_simp
  linarith

end
end A270706.Sift
