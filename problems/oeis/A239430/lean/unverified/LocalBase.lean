import Mathlib

/-!
# A prime count and a square count in two summand intervals

Source: https://oeis.org/A239430 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239430

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239430, indexed from 1. The two summands have distinct roles. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n - k))).card

end OMA.S_oeis_a239430
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def inc (u : ℕ) := if u.Prime then 1 else 0

lemma pi_step (n : ℕ) : primeCounting (n+1) = primeCounting n + inc (n+1) :=
  count_succ Nat.Prime (n+1)

lemma step (n : ℕ) :
    intervalCount (n+1) + inc (n+1) =
      intervalCount n + inc (2*n+1) + (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    decide
  have h : inc (2*n+1+1) = 0 := by
    rw [show 2*n+1+1 = 2*(n+1) by omega, inc,
      if_neg (Nat.not_prime_mul (by decide) (by omega))]
  have hl := monotone_primeCounting (show n ≤ 2*n by omega)
  have hu := monotone_primeCounting (show n+1 ≤ 2*n+1+1 by omega)
  unfold intervalCount
  rw [show 2*(n+1) = 2*n+1+1 by omega, pi_step (2*n+1), pi_step (2*n),
      pi_step n, h, if_neg hn]
  rw [pi_step (2*n+1), pi_step (2*n), pi_step n, h] at hu
  omega



lemma step_bounds (n : ℕ) :
    intervalCount (n+1) ≤ intervalCount n + 1 ∧
    intervalCount n ≤ intervalCount (n+1) + 1 := by
  by_cases hn : n = 0
  · subst n; decide
  have h := step n
  rw [if_neg hn] at h
  unfold inc at h
  split_ifs at h <;> omega

lemma lipschitz {x y : ℕ} (h : x ≤ y) :
    intervalCount y + x ≤ intervalCount x + y ∧
    intervalCount x + x ≤ intervalCount y + y := by
  induction y, h using Nat.le_induction with
  | base => omega
  | succ y _ ih =>
    have := step_bounds y
    omega

lemma level {l r v : ℕ} (hlr : l ≤ r) (lo : intervalCount l < v) (hi : v ≤ intervalCount r) :
    ∃ t ∈ Ioc l r, intervalCount t = v := by
  induction r, hlr using Nat.le_induction with
  | base => omega
  | succ r _ ih =>
    by_cases hv : v ≤ intervalCount r
    · obtain ⟨t,ht,he⟩ := ih hv
      exact ⟨t,mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1, (mem_Ioc.mp ht).2.trans r.le_succ⟩,he⟩
    · have := step_bounds r
      exact ⟨r+1,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by omega⟩


lemma pi_small (x : ℕ) : primeCounting x ≤ x := by
  rw [← primesLE_card_eq_primeCounting]
  have h : primesLE x ⊆ Ioc 0 x :=
    fun _ hp => mem_Ioc.mpr ⟨(prime_of_mem_primesLE hp).pos, le_of_mem_primesLE hp⟩
  simpa using card_le_card h


def primesTo (y : ℕ) := (Ioc 0 y).filter fun k => (intervalCount k).Prime
def squaresFrom (N y : ℕ) := (Ioc N y).filter fun m => IsSquare (intervalCount m)

lemma many_primes (y : ℕ) :
    primeCounting (intervalCount y) ≤ (primesTo y).card := by
  rw [← primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_surjOn intervalCount
  intro v hv
  obtain ⟨hvy,hp⟩ := mem_primesLE.mp hv
  have hz : intervalCount 0 = 0 := by decide
  obtain ⟨t,ht,he⟩ := level (Nat.zero_le y) (by rw [hz]; exact hp.pos : intervalCount 0 < v) hvy
  exact ⟨t, mem_filter.mpr ⟨ht,he.symm ▸ hp⟩, he⟩

lemma many_squares {N y : ℕ} (h : N ≤ y) :
    (intervalCount y).sqrt - (intervalCount N).sqrt ≤ (squaresFrom N y).card := by
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_surjOn (fun m => (intervalCount m).sqrt)
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  obtain ⟨t,ht,he⟩ := level h (Nat.sqrt_lt.mp hl) (Nat.le_sqrt.mp hh)
  refine ⟨t, mem_filter.mpr ⟨ht, ⟨u,he⟩⟩, ?_⟩
  simp only [he, Nat.sqrt_eq]


def rich (N B T : ℕ) := (Ioc N B).filter fun n => T ≤ a n

lemma partition_rect {N B y z : ℕ} (hb : z+y ≤ B) (T : ℕ) :
    (primesTo z).card * (squaresFrom N y).card ≤
      (rich N B T).card * (squaresFrom N y).card + B * T := by
  let pairs := primesTo z ×ˢ squaresFrom N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ a n then (squaresFrom N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show a n ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp h1
        obtain ⟨hm,hs'⟩ := mem_filter.mp h2
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rwa [show n-p.1 = p.2 by omega]
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _


end A239430
open OMA.S_oeis_a239430
namespace A239430
namespace Local
noncomputable section
open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction

def lf (n : ℕ) := Real.log (n.factorial : ℝ)
def V (n : ℕ) := lf n - lf (n/2) - lf (n/3) - lf (n/5) + lf (n/30)

lemma lf_eq {n N : ℕ} (h : n ≤ N) :
    lf n = ∑ d ∈ Icc 0 N, (↑(n/d) : ℝ) * Λ d := by
  induction n with
  | zero => simp [lf]
  | succ n ih =>
    have hd : ((Icc 0 N).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun x => ⟨x.2, by omega⟩,fun x =>
        ⟨⟨Nat.zero_le _, (Nat.le_of_dvd (Nat.succ_pos n) x.1).trans h⟩, x.1⟩⟩
    have hl : lf (n+1) = lf n + Real.log (↑(n+1) : ℝ) := by
      rw [lf,lf,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
        add_comm]
    rw [hl,ih (by omega), ← vonMangoldt_sum, ← hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun d _ => ?_)
    rw [Nat.succ_div]
    split <;> push_cast <;> ring

def wt (u : ℕ) : ℝ :=
  (u:ℝ) - ↑(u/2 : ℕ) - ↑(u/3 : ℕ) - ↑(u/5 : ℕ) + ↑(u/30 : ℕ)

lemma wt_bounds (u : ℕ) : (wt u = 0 ∨ wt u = 1) ∧ (1 ≤ u → u ≤ 5 → wt u = 1) := by
  have he : u + u/30 = u/2 + u/3 + u/5 ∨ u + u/30 = u/2 + u/3 + u/5 + 1 := by omega
  unfold wt
  constructor
  · rcases he with h|h
    · left
      have hh := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at hh
      linarith
    · right
      have hh := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at hh
      linarith
  · intro hl hu
    interval_cases u <;> norm_num


lemma V_eq (n : ℕ) : V n = ∑ d ∈ Icc 0 n, wt (n/d) * Λ d := by
  rw [V, lf_eq (le_refl n), lf_eq (Nat.div_le_self n 2), lf_eq (Nat.div_le_self n 3),
    lf_eq (Nat.div_le_self n 5),lf_eq (Nat.div_le_self n 30)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  have div (b : ℕ) : n/b/d = n/d/b := by rw [Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul]
  rw [div 2,div 3,div 5,div 30, wt]
  ring

lemma psi_V (n : ℕ) :
    V n ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ V n + Chebyshev.psi ↑(n/6 : ℕ) := by
  have sub : ((Icc 0 n).filter fun x => x ≤ n/6) = Icc 0 (n/6) := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  rw [V_eq, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
    Nat.floor_natCast,Nat.floor_natCast, ← sub, sum_filter]
  constructor
  · apply sum_le_sum
    intro d _
    rcases (wt_bounds (n/d)).1 with h|h <;> simp [h]
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h : d ≤ n/6
    · rcases (wt_bounds (n/d)).1 with e|e <;> simp [h,e]
    have hn := (mem_Icc.mp hd).2
    have hp : 0 < d := by omega
    have hlo : 1 ≤ n/d := Nat.le_div_iff_mul_le hp |>.mpr (by simpa)
    have hhi : n/d < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    simp [(wt_bounds (n/d)).2 hlo (by omega),h]


lemma log_diff {x : ℝ} (hx : 0 < x) :
    x * (Real.log (x+1) - Real.log x) ≤ 1 ∧
    1 ≤ (x+1) * (Real.log (x+1) - Real.log x) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1 h2
  rw [le_sub_iff_add_le, le_div_iff₀ hx] at h1
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h2
  constructor <;> nlinarith

lemma lf_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ lf n - n * Real.log n + n ∧ lf n - n * Real.log n + n ≤ 1 + Real.log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [lf]
  | succ n hn ih =>
    have he : lf (n+1) = lf n + Real.log (↑n + 1) := by
      rw [lf,lf,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
          Nat.cast_succ,add_comm]
    have := log_diff (show 0 < (n:ℝ) by exact_mod_cast hn)
    rw [he,Nat.cast_succ]
    constructor <;> linarith

lemma scaled_lf {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    1 ≤ lf (s*n) - s*n*(Real.log s + Real.log n) + (s:ℝ)*n ∧
    lf (s*n) - s*n*(Real.log s + Real.log n) + (s:ℝ)*n ≤
      1 + Real.log s + Real.log n := by
  have h := lf_bounds (Nat.mul_pos hs hn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  simpa only [add_assoc] using h


def C := (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5)

lemma C_bounds : 27.63 < C ∧ C < 27.66 := by
  unfold C
  constructor
  · linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

lemma V_approx {n : ℕ} (hn : 0 < n) :
    C*n - 20 - 3*Real.log n ≤ V (30*n) ∧ V (30*n) ≤ C*n + 20 + 2*Real.log n := by
  have h1 := scaled_lf (show 0 < 1 by decide) hn
  have h6 := scaled_lf (show 0 < 6 by decide) hn
  have h10 := scaled_lf (show 0 < 10 by decide) hn
  have h15 := scaled_lf (show 0 < 15 by decide) hn
  have h30 := scaled_lf (show 0 < 30 by decide) hn
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← e6,← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul, Real.log_one, e6, e10, e15, e30]
    at h1 h6 h10 h15 h30
  rw [V, show 30*n/2 = 15*n by omega, show 30*n/3 = 10*n by omega,
      show 30*n/5 = 6*n by omega, show 30*n/30 = n by omega, C]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]


lemma log_small {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ ε * (n : ℝ)^r := by
  have h := (isLittleO_log_rpow_atTop hr).bound he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at hn
  exact (le_abs_self _).trans hn

lemma V_bounds :
    ∀ᶠ n : ℕ in atTop,
      0.9209 * (30*n:ℕ) ≤ V (30*n) ∧ V (30*n) ≤ 0.9221 * (30*n:ℕ) := by
  filter_upwards [eventually_ge_atTop 10000,
    log_small (r := 1) (ε := 0.0001) (by norm_num) (by norm_num)] with n hn hl
  rw [Real.rpow_one] at hl
  have h : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := V_approx (show 0 < n by omega)
  obtain ⟨h₁,h₂⟩ := C_bounds
  push_cast
  constructor <;> nlinarith

lemma mult_top {m : ℕ} (hm : 0 < m) : Tendsto (fun n : ℕ => m*n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hm) tendsto_id


lemma psi_bounds :
    ∀ᶠ n : ℕ in atTop, 0.9209 * (6480*n:ℕ) ≤ Chebyshev.psi (6480*n:ℕ) ∧
      Chebyshev.psi (6480*n:ℕ) ≤ 1.111 * (6480*n:ℕ) := by
  filter_upwards [V_bounds, (mult_top (by decide : 0 < 6)).eventually V_bounds,
    (mult_top (by decide : 0 < 36)).eventually V_bounds,
    (mult_top (by decide : 0 < 216)).eventually V_bounds] with n h1 h6 h36 h216
  norm_num only [← mul_assoc, show 30*216 = 6480 by decide,show 30*36=1080 by decide,
    show 30*6=180 by decide] at h216 h36 h6
  have h0 := psi_V (6480*n)
  have h2 := psi_V (1080*n)
  have h3 := psi_V (180*n)
  have h4 := psi_V (30*n)
  rw [show 6480*n/6 = 1080*n by omega] at h0
  rw [show 1080*n/6 = 180*n by omega] at h2
  rw [show 180*n/6 = 30*n by omega] at h3
  rw [show 30*n/6 = 5*n by omega] at h4
  have h5 := Chebyshev.psi_le_const_mul_self (by positivity : (0:ℝ) ≤ (↑(5*n:ℕ) : ℝ))
  have hlog : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  push_cast at *
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]


lemma psi_all :
    ∀ᶠ n : ℕ in atTop, 0.9205 * n ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ 1.112 * n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 psi_bounds
  filter_upwards [eventually_ge_atTop (6480*B+20000000)] with n hn
  let q := n/6480
  have hq : B ≤ q := by unfold q; omega
  have hl : 6480*q ≤ n := by unfold q; omega
  have hu : n ≤ 6480*(q+1) := by unfold q; omega
  have h1 := (hB q hq).1.trans (Chebyshev.psi_mono (Nat.cast_le.mpr hl))
  have h2 := (Chebyshev.psi_mono (Nat.cast_le.mpr hu)).trans (hB (q+1) (by omega)).2
  have h3 : (20000000:ℝ) ≤ n := by exact_mod_cast (show 20000000 ≤ n by omega)
  have h4 : (6480:ℝ)*q ≤ n := by exact_mod_cast hl
  have h5 : (n:ℝ) ≤ 6480*((q:ℝ)+1) := by exact_mod_cast hu
  push_cast at h1 h2
  constructor <;> linarith

lemma theta_all :
    ∀ᶠ n : ℕ in atTop, 0.920 * n ≤ Chebyshev.theta n ∧ Chebyshev.theta n ≤ 1.112 * n := by
  filter_upwards [psi_all, eventually_ge_atTop 1,
    log_small (r := 1/2) (ε := 0.00025) (by norm_num) (by norm_num)] with n h hn hs
  refine ⟨?_,(Chebyshev.theta_le_psi _).trans h.2⟩
  rw [← Real.sqrt_eq_rpow] at hs
  have hp := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity), Real.sqrt_nonneg n]


lemma theta_difference {n : ℕ} (hn : 0 < n) :
    (intervalCount n : ℝ) * Real.log n ≤ Chebyshev.theta (2*n:ℕ) - Chebyshev.theta n ∧
    Chebyshev.theta (2*n:ℕ) - Chebyshev.theta n ≤
      (intervalCount n : ℝ) * Real.log (2*n:ℕ) := by
  have hs := Nat.primesLE_mono (show n ≤ 2*n by omega)
  have he : (Nat.primesLE (2*n) \ Nat.primesLE n).card = intervalCount n := by
    rw [card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub hs, ← he, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const,← sum_const]
  constructor
  · apply sum_le_sum
    intro i hi
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hi
    have hgt : n < i := lt_of_not_ge fun h => hx (Nat.mem_primesLE.mpr
      ⟨h,Nat.prime_of_mem_primesLE hp⟩)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)
  · apply sum_le_sum
    intro i hi
    have hp := (mem_sdiff.mp hi).1
    have hpos := (Nat.prime_of_mem_primesLE hp).pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_mem_primesLE hp)


lemma log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma F_bounds : ∀ᶠ n : ℕ in atTop,
    0.71 * n ≤ intervalCount n * Real.log n ∧
    intervalCount n * Real.log n ≤ 1.304 * n := by
  filter_upwards [theta_all, (mult_top (by decide : 0 < 2)).eventually theta_all,
    log_grows.eventually (eventually_ge_atTop 50), eventually_ge_atTop 2] with n h h2 hl hn
  have hd := theta_difference (show 0 < n by omega)
  change (50 : ℝ) ≤ Real.log n at hl
  push_cast at h2 hd
  rw [Real.log_mul (by norm_num) (by positivity)] at hd
  have hf : 0 ≤ (intervalCount n : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (show 50*Real.log 2 ≤ Real.log n by
    linarith [Real.log_two_lt_d9]) hf
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

lemma F_separation : ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 197*n ≤ 100*y → y ≤ 2*n →
    0.066 * n ≤ ((intervalCount y : ℝ) - intervalCount n) * Real.log n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 F_bounds
  filter_upwards [eventually_ge_atTop (B+2),
    log_grows.eventually (eventually_ge_atTop 50)] with n hn hl
  intro y hy hu
  have h1 := (hB n (by omega)).2
  have h2 := (hB y (by omega)).1
  have hp : 0 < y := by omega
  have hn0 : 0 < n := by omega
  change (50 : ℝ) ≤ Real.log n at hl
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < y)
    (by exact_mod_cast hu : (y:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have h4 : (197:ℝ)*n ≤ 100*y := by exact_mod_cast hy
  have h5 := mul_le_mul_of_nonneg_left
    (show Real.log y ≤ 1.02*Real.log n by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (intervalCount y))
  linarith [Nat.cast_nonneg (α := ℝ) n]


end
end Local
end A239430
