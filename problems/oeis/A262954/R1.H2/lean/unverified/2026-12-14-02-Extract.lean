import Peel7
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}

def coeff (c n d : ℕ) : ℝ := (chi c d:ℝ)*(blocked n d).card/d
def primeSum (c n X : ℕ) (w : ℕ → ℝ) := ∑ e ∈ reducedSet X,coeff c n e*w e
def whole (c n X : ℕ) (w : ℕ → ℝ) := ∑ d ∈ roughSet 2 X,(mean c n d).re*w d
def scaled (w : ℕ → ℝ) (e j : ℕ) := w (7^j*e)
def local7 (c n k : ℕ) (w : ℕ → ℝ) (e : ℕ) := seven n c e k (scaled w e)

theorem seven_sign (c k : ℕ) : (chi c (7^k):ℝ) = (-1:ℝ)^k := by
  have he : chi c 7 = -1 := by unfold chi valid;split_ifs <;> norm_num at * <;> split_ifs at * <;> norm_num at *
  induction k with
  | zero => simp [chi,valid]
  | succ k ih =>
    rw [pow_succ,chi_mul c (seven_odd k) (by decide),Int.cast_mul,ih,he,Int.cast_neg,
      Int.cast_one,pow_succ]

theorem coeff_mul (hd : d%2=1) (he : e%2=1) (hc : d.Coprime e) (c n : ℕ) :
    coeff c n (d*e) = coeff c n d * coeff c n e := by
  rw [coeff,coeff,coeff,chi_mul c hd he,Local.blocked_mul (by omega) (by omega) hc]
  push_cast
  ring

theorem coeff_pow (n c k : ℕ) :
    coeff c n (7^k) = (-1:ℝ)^k * (Local.ratio n 7 k:ℝ) := by
  rw [coeff,seven_sign,Local.ratio]
  push_cast
  ring

theorem factor_at (he : e ∈ reducedSet X) (c n j : ℕ) (w : ℕ → ℝ) :
    (mean c n (7^(j+1)*e)).re * w (7^(j+1)*e) =
      -(coeff c n e*((-1:ℝ)^j * (scaled w e (j+1)*Local.ratio n 7 (j+1)))) := by
  obtain ⟨_,_,ho,hg⟩ := reduced_mem.mp he
  have hc := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hg).pow_left (j+1)
  have hs : share c n (7^(j+1)*e)=1 := by
    rw [share,if_pos (Or.inr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j+1≠0)) _))]
  rw [site_eq (odd_product (seven_odd _) ho),hs,one_mul]
  change coeff c n _ * _ = _
  rw [coeff_mul (seven_odd _) ho hc,coeff_pow,pow_succ (-1:ℝ),scaled]
  ring

theorem extract (hk : X<7^(k+1)) (c n : ℕ) (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0) :
    whole c n X w = primeSum c n X (local7 c n k w) := by
  rw [whole,peel_all _ (fun d hd => by rw [hs d hd,mul_zero]) hk,primeSum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_range_succ',sum_congr rfl (fun j _ => factor_at he c n j w),sum_neg_distrib,
    ← mul_sum,pow_zero,one_mul,site_eq (reduced_mem.mp he).2.2.1,local7,seven,
    show scaled w e 0 = w e by simp [scaled]]
  unfold coeff
  ring

theorem whole_eq_avg (g : Data n H T) (hi : i < H) (c m : ℕ) :
    (avg c n H T m i).re = whole c n (2*T) (Majority.weight T m (res n i)) := by
  rw [avg,Complex.re_sum,whole]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    panel_eq g hi (mem_rough.mp hd).1,mul_comm]

theorem weight_stop (m T R d : ℕ) (h : 2*T<d) : Majority.weight T m R d=0 := by
  rw [Majority.weight,if_neg (by omega),if_neg h.not_ge]

theorem weight_anti (ht : 0<T) (hr : R ≤ T^2) (m : ℕ) : Antitone (Majority.weight T m R) := by
  apply antitone_nat_of_succ_le
  intro d
  by_cases h : d<2*T
  · exact decrease ht hr h m
  rw [weight_stop _ _ _ _ (by omega)]
  rcases lt_or_eq_of_le (not_lt.mp h) with hh|hh
  · rw [weight_stop _ _ _ _ hh]
  exact (weight_in ht hr hh.ge m).1

theorem weight_nn (ht : 0<T) (hr : R ≤ T^2) (m d : ℕ) :
    0 ≤ Majority.weight T m R d := by
  by_cases hd : d≤2*T
  · exact (weight_in ht hr hd m).1
  rw [weight_stop _ _ _ _ (by omega)]

end
end A262954.Wide
