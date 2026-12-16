import GlobalLog
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def resid (X q n : ℕ) : ℝ :=
  (signedSegment n q X 0 - X * primitiveAF n q)/q

lemma rotate {m : ℕ} {f : ℕ → ℂ} (h : ∀ n, f (m+n) = f n) (l : ℕ) :
    ∑ n ∈ range m, f (l+n) = ∑ n ∈ range m, f n := by
  have ht := sum_range_add f l m
  rw [add_comm l m,sum_range_add] at ht
  simp_rw [h] at ht
  rw [add_comm] at ht
  exact add_left_cancel ht.symm

lemma translate (a n i q : ℕ) (x : ℤ) :
    wave (i*((shift (a+n) x:ℝ)/q)) =
      wave (((↑(i*8*a):ℤ):ℝ)/q) * wave (i*((shift n x:ℝ)/q)) := by
  rw [←wave_add]
  congr 1
  unfold shift
  push_cast
  ring

lemma vanish_wave {m q l i : ℕ} (hq : 0 < q) (hc : q.Coprime 8)
    (hi : i ∈ nums q) (hd : q ∣ m) (he : l ∣ m) (hn : ¬q ∣ l)
    {g : ℕ → ℝ} (hg : cycles l g) (x : ℤ) :
    ∑ n ∈ range m, (wave (i*((shift n x:ℝ)/q))).re * g n = 0 := by
  let f := fun n => wave (i*((shift n x:ℝ)/q)) * (g n:ℂ)
  have ht (a n : ℕ) (ha : l ∣ a) :
      f (a+n) = wave (((↑(i*8*a):ℤ):ℝ)/q) * f n := by
    have eq : g (a+n) = g n := hg (by simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd ha])
    dsimp only [f]
    rw [eq,translate,mul_assoc]
  have h1 (n : ℕ) : f (m+n) = f n := by
    rw [ht m n he,(wave_frac_iff hq _).mpr (by exact_mod_cast dvd_mul_of_dvd_right hd (i*8)),one_mul]
  have h2 := rotate h1 l
  simp_rw [fun n => ht l n dvd_rfl,←mul_sum] at h2
  have h3 : wave (((↑(i*8*l):ℤ):ℝ)/q) ≠ 1 := by
    rw [Ne,wave_frac_iff hq,Int.natCast_dvd_natCast]
    exact fun h => hn (((mem_num.mp hi).2.symm.mul_right hc).dvd_of_dvd_mul_left h)
  have h4 := congrArg Complex.re (Classical.byContradiction (fun h => h3 ((mul_eq_right₀ h).mp h2)) : ∑ n ∈ range m, f n = 0)
  simpa [f, Complex.re_sum] using h4



lemma vanish_segment {m q l : ℕ} (hq : 0 < q) (hc : q.Coprime 8)
    (hd : q ∣ m) (he : l ∣ m) (hn : ¬q ∣ l)
    {g : ℕ → ℝ} (hg : cycles l g) (X : ℕ) :
    ∑ n ∈ range m, signedSegment n q X 0 * g n = 0 := by
  have h1 : q ≠ 1 := by rintro rfl; exact hn (one_dvd _)
  simp only [signedSegment,ram,if_neg h1,zero_add, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [sum_comm]
  exact sum_eq_zero fun _ hi => vanish_wave hq hc hi hd he hn hg _

lemma rewrite_resid {q : ℕ} (hq : 0 < q) (X n : ℕ) :
    resid X q n = (signedSegment n q X 0 - (X/q:ℝ)*signedSegment n q q 0)/q := by
  have h : signedSegment n q q 0 = q * primitiveAF n q := by
    simpa [signedSegment,rwave] using full_period hq n
  rw [resid,h,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma vanish {m q l : ℕ} (hq : 0 < q) (hc : q.Coprime 8)
    (hd : q ∣ m) (he : l ∣ m) (hn : ¬q ∣ l)
    {g : ℕ → ℝ} (hg : cycles l g) (X : ℕ) :
    ∑ n ∈ range m, resid X q n * g n = 0 := by
  simp only [rewrite_resid hq,div_mul_eq_mul_div,sub_mul,mul_assoc,←sum_div,
    sum_sub_distrib,←mul_sum,vanish_segment hq hc hd he hn hg,mul_zero,sub_zero,zero_div]

lemma resid_cycle {q : ℕ} (hq : 0 < q) (X : ℕ) : cycles q (resid X q) := by
  intro a b h
  have e (L : ℕ) : signedSegment a q L 0 = signedSegment b q L 0 := by
    unfold signedSegment ram
    refine sum_congr rfl fun i _ => congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
    have hh (x : ℤ) : shift a x ≡ shift b x [ZMOD (q:ℤ)] :=
      (((Int.natCast_modEq_iff.mpr h).mul_left 8).add_right 1).sub_right _
    rw [wave_nat_mul,wave_nat_mul,wave_congr hq (hh _)]
  rw [rewrite_resid hq,rewrite_resid hq,e,e]


end
end A270706.Level
