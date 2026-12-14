import R3f
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def height (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p
def mass (s : Finset ℕ) : ℝ := ∏ p ∈ s, odds p

def B (N : ℕ) := ∑ s ∈ (primes N).powerset, mass s

def G (N : ℕ) (u : ℝ) :=
  ∑ s ∈ (primes N).powerset with height s ≤ u, mass s

def ramp (u : ℝ) (s : Finset ℕ) := max (u-height s) 0

def A (N : ℕ) (u : ℝ) :=
  ∑ s ∈ (primes N).powerset, mass s * ramp u s

theorem hpos {N : ℕ} {s : Finset ℕ} (hs : s ∈ (primes N).powerset) :
    0 ≤ height s := sum_nonneg fun p hp => Real.log_nonneg
      (by exact_mod_cast (mem_primes.mp (mem_powerset.mp hs hp)).1.pos)

theorem mpos {N : ℕ} {s : Finset ℕ} (hs : s ∈ (primes N).powerset) :
    0 < mass s := prod_pos fun _ hp => odds_pos (mem_powerset.mp hs hp)

theorem B_prod (N : ℕ) : B N = ∏ p ∈ primes N, (1+odds p) := by
  rw [prod_one_add]; rfl

theorem B_ge (N : ℕ) : 1 ≤ B N := by
  rw [B_prod]
  exact one_le_prod fun _ hp => le_add_of_nonneg_right (odds_pos hp).le

theorem G_ge {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : 1 ≤ G N u := by
  have he : ∅ ∈ (primes N).powerset.filter (fun s => height s ≤ u) := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [height]⟩
  exact le_trans (le_of_eq (by simp [mass] : 1 = mass ∅))
    (single_le_sum (fun _ h => (mpos (mem_filter.mp h).1).le) he)

theorem G_mono (N : ℕ) : Monotone (G N) := by
  intro u v huv
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 huv⟩)
    (fun _ h _ => (mpos (mem_filter.mp h).1).le)

theorem G_le (N : ℕ) (u : ℝ) : G N u ≤ B N :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ h _ => (mpos h).le


theorem shift_mass {N p : ℕ} (hp : p ∈ primes N) (f : Finset ℕ → ℝ) :
    ∑ s ∈ (primes N).powerset, mass s * f s =
      ∑ s ∈ ((primes N).erase p).powerset, mass s * (f s + odds p * f (insert p s)) := by
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p (primes N)),← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have he : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
  rw [mass,mass,prod_insert he]
  ring

theorem primesum (N : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ (primes N).powerset, mass s * (height s * f (height s)) =
    ∑ p ∈ primes N, odds p * Real.log p *
      ∑ s ∈ ((primes N).erase p).powerset, mass s * f (height s + Real.log p) := by
  let L (p : ℕ) (s : Finset ℕ) := if p ∈ s then Real.log p * f (height s) else 0
  have he (s : Finset ℕ) (hs : s ∈ (primes N).powerset) :
      mass s * (height s * f (height s)) = ∑ p ∈ primes N, mass s * L p s := by
    unfold L
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hs),← sum_mul]
    rfl
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [shift_mass hp (L p),mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
  simp only [L,h,if_false,mem_insert_self,if_true,height,sum_insert h]
  rw [add_comm (Real.log p)]
  ring


theorem omit_sum {N p : ℕ} (hp : p ∈ primes N) {f : ℝ → ℝ}
    (hn : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    let q := ∑ s ∈ (primes N).powerset, mass s * f (height s)
    let r := ∑ s ∈ ((primes N).erase p).powerset, mass s * f (height s)
    g p*q ≤ odds p*r ∧ r ≤ q := by
  dsimp only
  rw [shift_mass hp (fun s => f (height s)),mul_sum,mul_sum]
  have he (s : Finset ℕ) (hs : s ∈ ((primes N).erase p).powerset) :
      0 < mass s ∧ f (height (insert p s)) ≤ f (height s) := by
    refine ⟨mpos (N:=N) (mem_powerset.mpr ((mem_powerset.mp hs).trans (erase_subset ..))),hf ?_⟩
    have h : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
    rw [height,height,sum_insert h]
    exact le_add_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.pos))
  constructor <;> apply sum_le_sum <;> intro s hs
  · have ha := mul_le_mul_of_nonneg_left (he s hs).2 (odds_pos hp).le
    calc
      _ ≤ g p * (mass s * (f (height s) + odds p * f (height s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ha) (he s hs).1.le) (g_range hp).1.le
      _ = g p * (1+odds p) * (mass s * f (height s)) := by ring
      _ = _ := by rw [g_mul_odds hp]
  · exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (odds_pos hp).le (hn _))) (he s hs).1.le

theorem first_moment {N : ℕ} (hn : 0 < N) :
    ∑ s ∈ (primes N).powerset, mass s * height s ≤ B N * (Real.log N + 27) := by
  have h := primesum N (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g_sum hn) (zero_le_one.trans (B_ge _)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => le_of_eq ?_
  have he := shift_mass hp (fun _ => 1)
  simp only [mul_one,← sum_mul] at he
  rw [B,he,show ∀ x : ℝ, x * (1+odds p)*(g p*Real.log p) =
      g p*(1+odds p) * Real.log p * x by intro x; ring,g_mul_odds hp]


theorem A_lower {N : ℕ} (hn : 0 < N) (u : ℝ) : B N * (u-Real.log N-27) ≤ A N u := by
  have h := first_moment hn
  have h₁ : ∑ s ∈ (primes N).powerset, mass s * (u-height s) ≤ A N u :=
    sum_le_sum fun _ hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (mpos hs).le
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h₁
  unfold B at *
  linarith only [h,h₁]

def cut (u x : ℝ) : ℝ := if x ≤ u then 1 else 0

theorem cut_nn (u t : ℝ) : 0 ≤ cut u t := by unfold cut; split <;> norm_num

theorem cut_anti (u : ℝ) : Antitone (cut u) := by
  intro a b h
  unfold cut
  split_ifs <;> norm_num1
  all_goals linarith

theorem G_eq (N : ℕ) (u : ℝ) :
    G N u = ∑ s ∈ (primes N).powerset, mass s * cut u (height s) := by
  simp [G,cut,sum_filter,mul_ite]

theorem G_identity (N : ℕ) (u : ℝ) :
    u*G N u - A N u =
    ∑ p ∈ primes N, odds p * Real.log p *
      ∑ s ∈ ((primes N).erase p).powerset, mass s * cut u (height s + Real.log p) := by
  rw [← primesum,G_eq,mul_sum,A,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : height s ≤ u
  · rw [cut,if_pos h,ramp,max_eq_left (by linarith)]; ring
  · rw [cut,if_neg h,ramp,max_eq_right (by linarith)]; ring


theorem log_nn {N p : ℕ} (hp : p ∈ primes N) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.pos)

theorem swapG (N : ℕ) (u : ℝ) (w : ℕ → ℝ) :
    (∑ p ∈ primes N, w p * Real.log p *
      ∑ s ∈ (primes N).powerset, mass s * cut u (height s + Real.log p)) =
    ∑ s ∈ (primes N).powerset, mass s *
      ∑ p ∈ logPrimes N (u-height s), w p * Real.log p := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [logPrimes,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold cut
  simp only [le_sub_iff_add_le']
  split <;> ring

theorem G_between (N : ℕ) (u : ℝ) :
    let T := fun w : ℕ → ℝ => ∑ s ∈ (primes N).powerset, mass s *
      ∑ p ∈ logPrimes N (u-height s), w p * Real.log p
    T g ≤ u*G N u - A N u ∧ u*G N u - A N u ≤ T odds := by
  dsimp only
  rw [← swapG,← swapG,G_identity]
  constructor <;> refine sum_le_sum fun p hp => ?_
  · have h := omit_sum hp (f:=fun t => cut u (t + Real.log p))
      (fun _ => cut_nn ..) (fun a b hab => cut_anti u (add_le_add_left hab _))
    rw [mul_right_comm,mul_right_comm (odds p)]
    exact mul_le_mul_of_nonneg_right h.1 (log_nn hp)
  · have h := omit_sum hp (f:=fun t => cut u (t + Real.log p))
      (fun _ => cut_nn ..) (fun a b hab => cut_anti u (add_le_add_left hab _))
    exact mul_le_mul_of_nonneg_left h.2 (mul_nonneg (odds_pos hp).le (log_nn hp))


theorem logPrimes_neg (N : ℕ) {v : ℝ} (hv : v < 0) : logPrimes N v = ∅ := by
  ext p
  simp only [logPrimes,mem_filter,notMem_empty,iff_false]
  exact fun h => hv.not_ge ((log_nn h.1).trans h.2)

theorem G_upper {N : ℕ} (hn : 0 < N) (u : ℝ) : (u-C)*G N u ≤ 2*A N u := by
  have h : u*G N u - A N u ≤ A N u + C * G N u := by
    refine (G_between N u).2.trans ?_
    rw [A,G_eq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [mul_left_comm C,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mpos hs).le
    unfold ramp cut
    split
    next h =>
      rw [max_eq_left (by linarith),mul_one]
      exact logPrimes_le hn (by linarith)
    next h => rw [max_eq_right (by linarith),logPrimes_neg N (by linarith)]; simp
  linarith


theorem G_lower {N : ℕ} (hn : 0 < N) (u : ℝ) :
    2*A N u - A N (u-Real.log N) ≤ (u+C)*G N u := by
  have h : A N u - A N (u-Real.log N) - C * G N u ≤ u*G N u - A N u := by
    refine le_trans ?_ (G_between N u).1
    rw [A,A,G_eq,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [mul_left_comm C,← mul_sub,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mpos hs).le
    have hz := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
    unfold ramp cut
    split
    next h =>
      rw [max_eq_left (by linarith),mul_one]
      apply le_trans _ (logPrimes_ge hn (by linarith : 0 ≤ u - height s))
      gcongr
      apply le_min
      · exact sub_le_self _ (le_max_right ..)
      · linarith [le_max_left (u - Real.log N - height s) 0]
    next h =>
      rw [max_eq_right (by linarith),max_eq_right (by linarith),logPrimes_neg N (by linarith)]
      simp
  linarith

end
end SplitSieve

end A262954
