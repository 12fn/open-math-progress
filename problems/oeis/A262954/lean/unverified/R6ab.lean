import R6aa
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
variable {d : Finset ℕ}
theorem cf_mod (c n : ℕ) (hd : d ⊆ ps Z X) :
    w (cf c n) d = cf c n (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [w,cf,modulus]
  | @insert p d hp ih =>
    obtain ⟨hm,hd⟩ := insert_subset_iff.mp hd
    have hh := mod_coprime (mem_ps.mp hm).2.2 hd hp
    rw [w,prod_insert hp,modulus,prod_insert hp]
    change cf c n p * w (cf c n) d = cf c n (p*modulus d)
    rw [ih hd,cf,cf,cf,Short.single_mul hh,Rat.cast_mul]

theorem short_cf (c n : ℕ) (hx : 0 < X) :
    ∑ m ∈ shortSet Z X, cf c n m = part (ps Z X) (cf c n) (Real.log X) := by
  rw [sum_short hx,part,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [cf_mod c n (mem_powerset.mp hd)]
  simp [cut]


def pred (c n Z X : ℕ) := ∑ d ∈ roughSet Z X, cf c n d
def cost (Z K : ℕ) := lossFactor Z K * (2*Real.exp (4*(K+7)))

theorem pred_error (hf : Fine K Z) (hy : X ≤ Z^K) (hx : 0 < X)
    (hn : 8*n+1 ≤ Z^K) (c : ℕ) :
    |pred c n Z X - part (ps Z X) (cf c n) (Real.log X)| ≤ cost Z K := by
  obtain ⟨hz,hl,_,he,_⟩ := hf
  rw [← short_cf c n hx,pred,← MainWeight.decompose Z X,add_sub_cancel_right]
  have hh : (∑ d ∈ repeated Z X, |cf c n d|) = ∑ d ∈ repeated Z X, |gauss n d| :=
    sum_congr rfl fun d hd => abs_cf c n (rough_odd hz (mem_rough.mp (mem_repeated.mp hd).1).2.2)
  exact (abs_sum_le_sum_abs ..).trans (hh.le.trans ((MainWeight.repeated_bound hz hy hn).trans
    (mul_le_mul_of_nonneg_left (MainWeight.absolute_le hz hl hy hx hn he)
      (by unfold lossFactor; positivity))))

theorem Vcf (hf : Fine K Z) (hy : X ≤ Z^K) (hx : 0 < X) (c n : ℕ) :
    V (ps Z X) (cf c n) ≤ Real.exp (4*(K+7)) := by
  have he : V (ps Z X) (cf c n) = V (ps Z X) (gauss n) := by
    unfold V
    refine sum_congr rfl fun d hd => ?_
    have hh := mem_powerset.mp hd
    rw [cf_mod c n hh,weight_mod n hh,abs_cf c n (rough_odd hf.1 (mod_rough hh))]
  have ht := RedLog.log_bound hx hy
  have hl := hf.2.1
  have h0 : 0 < Real.log Z := by linarith
  rw [he]
  apply (V_le (Nat.zero_lt_of_lt hf.1) h0 hx (gauss_valid hf.1 X n)).trans
  rw [Real.exp_le_exp,div_le_iff₀ h0]
  linarith only [ht,hl]

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)

def mass (n Z X : ℕ) := ∑ p ∈ ps Z X, excess (gauss n) p

def spare (K : ℕ) : ℝ := 1/(16*Real.exp (4*(K+7)))
theorem spare_pos (K : ℕ) : 0 < spare K := by unfold spare; positivity

theorem ps_incr (hx : X ≤ Y) : ps Z X ⊆ ps Z Y := by
  intro p hp
  obtain ⟨a,b,c⟩ := mem_ps.mp hp
  exact mem_ps.mpr ⟨a,b.trans hx,c⟩

theorem prime_two (hz : 1 < Z) (hx : X ≤ Y) (n : ℕ) :
    |∑ p ∈ ps Z X, cf 2 n p| ≤ mass n Z Y + 4*Eight.limit/Real.log Z := by
  have h : |(∑ p ∈ ps Z X, cf 2 n p) - ∑ p ∈ ps Z X, Eight.model p| ≤ mass n Z Y := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs ..)
    rw [sum_congr rfl (fun p hp => cf_model hz hp n)]
    exact sum_le_sum_of_subset_of_nonneg (ps_incr hx)
      (fun p hp _ => e_nn (gauss_valid hz Y n) hp)
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h,Eight.model_sum hz X]

structure Ready (Z K : ℕ) : Prop where
  fine : Fine K Z
  low : 4/(Z:ℝ) ≤ spare K
  log_low : 4*Eight.limit/Real.log Z ≤ spare K
  small : cost Z K ≤ 1/4

theorem min_two (hr : Ready Z K) (hn : 8*n+1 ≤ Z^K) (hx : 0 < X) (hu : X ≤ Y)
    (hy : Y ≤ Z^K) (he : mass n Z Y ≤ spare K) : 1/2 ≤ pred 2 n Z X := by
  have hz := hr.fine.1
  have hs := spare_pos K
  have ha (p) (hp : p ∈ ps Z X) : |cf 2 n p| ≤ 2*spare K := by
    rw [abs_cf _ _ ((mem_ps.mp hp).2.2.eq_two_or_odd.resolve_left
      (by have := (mem_ps.mp hp).1;omega))]
    apply (gauss_valid hz X n p hp).1.trans
    have ht : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
    exact (div_le_div_of_nonneg_left (by norm_num) ht
      (by exact_mod_cast (mem_ps.mp hp).1.le : (Z:ℝ) ≤ p)).trans (by linarith only [hs,hr.low])
  have hb (t : ℝ) : |∑ p ∈ ps Z X with Real.log (p:ℕ) ≤ t, cf 2 n p| ≤ 2*spare K := by
    rw [ps_log]
    exact (prime_two hz ((min_le_left X _).trans hu) n).trans (by linarith only [he,hr.log_low])
  have hv := marked_le ha (by positivity) hb (Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X))
  have hm := hv.trans (mul_le_mul_of_nonneg_right (Vcf hr.fine (hu.trans hy) hx 2 n)
    (by positivity))
  have hh : Real.exp (4*((K:ℝ)+7))*(2*spare K) = 1/8 := by unfold spare;field_simp;ring
  rw [hh] at hm
  have ht := (pred_error hr.fine (hu.trans hy) hx hn 2).trans hr.small
  linarith only [abs_le.mp hm,abs_le.mp ht]

end
end Joint

end A262954
