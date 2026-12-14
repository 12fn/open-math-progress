import R3e
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem sum_log_lower {N : ℕ} (hn : 0 < N) :
    N * (Real.log N - 1) ≤ ∑ i ∈ Icc 1 N, Real.log i := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by positivity
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/n by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at h
    have h₁ : Real.log (n+1)-Real.log n ≤ 1/n := h.trans_eq (by field_simp; ring)
    rw [le_div_iff₀ hp] at h₁
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [ih,h₁]

theorem mertens_lower {N : ℕ} (hn : 0 < N) :
    Real.log N - 1 ≤ ∑ q ∈ Icc 1 N, Λ q / q := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  apply (sum_log_lower hn).trans
  rw [← log_eq,mul_sum]
  apply sum_le_sum
  intro q hq
  have hp : 0 < q := (mem_Icc.mp hq).1
  have h : (↑(N/q:ℕ):ℝ) ≤ N/(q:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N q
  exact (mul_le_mul_of_nonneg_right h vonMangoldt_nonneg).trans_eq (by ring)


def extra (n : ℕ) := (if n.Prime then 0 else Λ n)/n
def surplus := ∑' n, extra n

theorem extra_nn (n : ℕ) : 0 ≤ extra n := by
  unfold extra
  split
  · simp
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem surplus_nn : 0 ≤ surplus := tsum_nonneg extra_nn

theorem extra_sum (S : Finset ℕ) : ∑ n ∈ S, extra n ≤ surplus := by
  have h₁ : Summable extra := by
    apply (vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr
    intro n
    have he : (n:ZMod 1) = 0 := Subsingleton.elim .. 
    simp [extra,vonMangoldt.residueClass,Set.indicator,he]
  exact h₁.sum_le_tsum S (fun n _ => extra_nn n)

def g (p : ℕ) : ℝ := 2/p
def odds (p : ℕ) : ℝ := g p / (1-g p)

def primes (N : ℕ) := {p ∈ Icc 1 N | p.Prime ∧ p%4=3}

theorem mem_primes {p N : ℕ} : p ∈ primes N ↔ p.Prime ∧ p%4=3 ∧ p ≤ N := by
  simp only [primes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

theorem g_sum {N : ℕ} (hn : 0 < N) :
    ∑ p ∈ primes N, g p * Real.log p ≤ Real.log N + 27 := by
  simpa only [g,div_mul_eq_mul_div] using bad_mertens hn
    (S:=primes N) (fun _ hp => mem_primes.mp hp)


theorem lower_term (p : ℕ) : Λ p / p - sign4 p * Λ p / p ≤
    (if p.Prime ∧ p%4=3 then g p * Real.log p else 0) +
      2*extra p + if p=2 then 1 else 0 := by
  by_cases hp : p.Prime
  · rw [extra,if_pos hp,vonMangoldt_apply_prime hp]
    by_cases h₂ : p = 2
    · subst p
      norm_num [sign4]
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have ho := hp.eq_two_or_odd.resolve_left h₂
    rcases (show p%4 = 1 ∨ p%4=3 by omega) with h|h <;>
      simp [h,hp,sign4,h₂,g]; exact le_of_eq (by ring)
  have h : -1 ≤ sign4 p := (abs_le.mp (sign4_abs p)).1
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ Λ p / p from
    div_nonneg vonMangoldt_nonneg (by positivity))
  rw [extra,if_neg hp,if_neg (show ¬(p.Prime ∧ p%4=3) by simp [hp]),mul_div_assoc]
  split <;> linarith

theorem g_lower {N : ℕ} (hn : 0 < N) :
    Real.log N - (22 + 2*surplus) ≤ ∑ p ∈ primes N, g p * Real.log p := by
  have hi := sum_le_sum (s:=Icc 1 N) fun p _ => lower_term p
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum] at hi
  have ht := (abs_le.mp (twisted_le hn)).2
  unfold twisted at ht
  have he : (∑ p ∈ Icc 1 N, if p=2 then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split <;> norm_num
  unfold primes
  linarith only [hi,he,ht,mertens_lower hn,extra_sum (Icc 1 N)]


theorem g_range {p N : ℕ} (hp : p ∈ primes N) : 0 < g p ∧ g p < 1 := by
  have hv := (mem_primes.mp hp).2.1
  have ht : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  exact ⟨by unfold g; positivity,(div_lt_one (by positivity)).mpr ht⟩

theorem odds_pos {p N : ℕ} (hp : p ∈ primes N) : 0 < odds p :=
  div_pos (g_range hp).1 (sub_pos.mpr (g_range hp).2)

theorem g_mul_odds {p N : ℕ} (hp : p ∈ primes N) : g p * (1 + odds p) = odds p := by
  have h := sub_pos.mpr (g_range hp).2
  unfold odds
  field_simp
  ring

theorem odds_diff {p N : ℕ} (hp : p ∈ primes N) :
    (odds p - g p) * Real.log p ≤ 12*extra (p^2) := by
  obtain ⟨hp,hv,_⟩ := mem_primes.mp hp
  have ht : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  have hs : 0 < (p:ℝ)-2 := by linarith
  have he : odds p - g p = 4/((p:ℝ)*(p-2)) := by
    unfold odds g
    have hh : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    field_simp
    ring
  rw [he,extra,if_neg (Nat.Prime.not_prime_pow (by decide)),vonMangoldt_apply_pow (by decide),
    vonMangoldt_apply_prime hp,Nat.cast_pow]
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  field_simp
  nlinarith

theorem odds_sum {N : ℕ} (hn : 0 < N) :
    ∑ p ∈ primes N, odds p * Real.log p ≤ Real.log N + (27 + 12*surplus) := by
  have hv := sum_le_sum (s:=primes N) (fun p hp => odds_diff hp)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hv
  have hs := extra_sum ((primes N).image (fun p => p^2))
  rw [sum_image (by intro p _ q _ he; exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he)] at hs
  linarith only [hv,hs,g_sum hn]


def C : ℝ := 30 + 12 * surplus

theorem C_ge : 30 ≤ C := by unfold C; linarith [surplus_nn]

def logPrimes (N : ℕ) (v : ℝ) := {p ∈ primes N | Real.log (p:ℕ) ≤ v}

theorem logPrimes_eq (N : ℕ) (v : ℝ) :
    logPrimes N v = primes (min N ⌊Real.exp v⌋₊) := by
  ext p
  simp only [logPrimes,mem_filter,mem_primes,le_min_iff]
  by_cases hp : p.Prime
  · have hv : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [Real.log_le_iff_le_exp hv, Nat.le_floor_iff (Real.exp_pos _).le]
    tauto
  · simp [hp]

theorem floor_log {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    let m := min N ⌊Real.exp v⌋₊
    0 < m ∧ Real.log m ≤ v ∧ min v (Real.log N) ≤ Real.log m + 1 := by
  let k := ⌊Real.exp v⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hv)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have hl : Real.log k ≤ v := (Real.log_le_iff_le_exp h).mpr (Nat.floor_le (by positivity))
  have hm : v ≤ Real.log k+1 := by
    have h₁ := Nat.lt_floor_add_one (Real.exp v)
    have h₂ : Real.exp v ≤ 2*k := by
      change Real.exp v < (k:ℝ)+1 at h₁
      linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    have h₃ := Real.log_le_log (Real.exp_pos v) h₂
    rw [Real.log_exp,Real.log_mul (by norm_num) h.ne'] at h₃
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  change 0 < min N k ∧ Real.log ↑(min N k) ≤ v ∧ _
  have hp : 0 < min N k := lt_min hn hk
  refine ⟨hp,(Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast min_le_right N k)).trans hl,?_⟩
  change _ ≤ Real.log ↑(min N k) + 1
  rcases le_total N k with h|h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans hm


theorem logPrimes_le {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    (∑ p ∈ logPrimes N v, odds p * Real.log p) ≤ v + C := by
  obtain ⟨hp,hl,_⟩ := floor_log hn hv
  rw [logPrimes_eq]
  exact (odds_sum hp).trans (by unfold C; linarith)

theorem logPrimes_ge {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    min v (Real.log N) - C ≤ ∑ p ∈ logPrimes N v, g p * Real.log p := by
  obtain ⟨hp,_,hl⟩ := floor_log hn hv
  rw [logPrimes_eq]
  apply le_trans _ (g_lower hp)
  unfold C
  linarith [surplus_nn]

end
end SplitSieve

end A262954
