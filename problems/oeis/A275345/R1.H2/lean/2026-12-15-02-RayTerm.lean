import RayRate
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def rayTerm (s r : Multiset ℕ) (B : ℝ) (n : ℕ) (v : ℝ) (i : ℕ) :=
  (sigPolyVal s (i+1) : ℝ)*v^(i+2)*(rayRate r B i)^n

lemma sigRay (s r : Multiset ℕ) (n i : ℕ) :
    sigPolyVal (s+n • r) i = sigPolyVal s i * sigPolyVal r i ^ n := by
  rw [sigPolyVal_add]
  congr 1
  induction n with
  | zero => simp [sigPolyVal]
  | succ n ih => rw [succ_nsmul,sigPolyVal_add,ih,pow_succ]

lemma ray_identity (s r : Multiset ℕ) (B : ℝ) (n : ℕ) (v : ℝ) (i : ℕ) :
    rayTerm s r B n v i = rayRate (s+n • r) (v*B^n) i := by
  rw [rayTerm,rayRate,rayRate,sigRay,Nat.cast_mul,Nat.cast_pow,mul_pow,mul_pow,← pow_mul,
    ← pow_mul,mul_comm (i+2) n]
  ring

lemma rayTerm_nonneg (s r : Multiset ℕ) {B : ℝ} (hb : 0 < B) (n : ℕ)
    {v : ℝ} (hv : 0 ≤ v) (i : ℕ) : 0 ≤ rayTerm s r B n v i := by
  have := rayRate_pos r hb i
  unfold rayTerm
  positivity

variable {s t r w : Multiset ℕ} {u B v : ℝ} {n i : ℕ}

lemma MatchAt.ray_sum (h : MatchAt (s+n • r) t u) (hu : u=v*B^n) :
    HasSum (rayTerm s r B n v) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm (s+n • r) h.hu.le h.hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es] at hh
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  rw [Finset.sum_range_one,sigPolyVal_zero_of_ne_zero h.hs h.sn,Nat.cast_zero,
    zero_mul,sub_zero] at ht
  have he := ht.mul_right u
  rw [mul_inv,mul_right_comm,inv_mul_cancel₀ h.hu.ne',one_mul] at he
  apply he.congr_fun
  intro j
  rw [ray_identity,← hu,rayRate,pow_succ u (j+1),mul_assoc]

lemma MatchAt.ray_le (h : MatchAt (s+n • r) t u) (hu : u=v*B^n)
    (hb : 0 < B) (hv : 0 ≤ v) (hi : rayRate r B i = 1) : v ≤ 5 := by
  have hh := h.ray_sum hu
  have he := hh.summable.le_tsum i (fun j _ => rayTerm_nonneg _ _ hb _ hv _)
  rw [hh.tsum_eq,rayTerm,hi,one_pow,mul_one] at he
  have h4 : u ≤ 4/5 := by
    by_contra! hlt
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hlt h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  have h5 : (1-u)⁻¹ ≤ 5 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have ha : 1 ≤ (sigPolyVal s (i+1) : ℝ) := by exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ i+1)
  by_contra! hx
  have hc : v ≤ v^(i+2) := le_self_pow₀ (by linarith) (by omega)
  exact hx.not_ge (hc.trans ((le_mul_of_one_le_left (by positivity) ha).trans (he.trans h5)))

lemma rayTerm_dom {k : ℕ} (hk : k ≤ n) (hv : 0 ≤ v) (hv' : v ≤ 5)
    (hb : 0 < B) {x : ℝ} (hi : rayRate r B i ≤ x) :
    rayTerm s r B n v i ≤ rayRate (s+k • r) (5*B^k) i * x^(n-k) := by
  rw [← ray_identity,rayTerm,rayTerm,show (rayRate r B i)^n =
    (rayRate r B i)^k * (rayRate r B i)^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk],
    ← mul_assoc]
  have hp := rayRate_pos r hb i
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' _) (by positivity)) (by positivity))
    (pow_le_pow_left₀ hp.le hi _) (by positivity) (by positivity)

end
end Granvik
