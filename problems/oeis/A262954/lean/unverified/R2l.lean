import R2k
open OMA.S_oeis_a262954
namespace A262954

namespace Arc
open Finset Local DivSum
noncomputable section

def char2 (k : ℕ) : ℝ := if k%2=1 then chi 2 k else 0
def kernelL (k : ℕ) : ℝ := char2 k / k
def series (t : ℕ) : ℝ := ∑ k ∈ Icc 1 t, kernelL k
def walk (t : ℕ) : ℝ :=
  if t%8 = 0 ∨ t%8 = 7 then 0 else if t%8 = 3 ∨ t%8 = 4 then 2 else 1

theorem char_mul (q k : ℕ) : char2 (q*k) = char2 q * char2 k := by
  by_cases hq : q%2=1
  · by_cases hk : k%2=1
    · have h : (q*k)%2=1 := by rw [Nat.mul_mod,hq,hk]
      simp [char2,hq,hk,h,chi_mul 2 hq hk]
    · have h : (q*k)%2=0 := by rw [Nat.mul_mod,show k%2=0 by omega]; simp
      simp [char2,hk,h]
  · have h : (q*k)%2=0 := by rw [Nat.mul_mod,show q%2=0 by omega]; simp
    simp [char2,hq,h]

theorem char_abs (k : ℕ) : |char2 k| ≤ 1 := by unfold char2 chi; split_ifs <;> norm_num

theorem kernel_mul (q k : ℕ) : kernelL (q*k) = kernelL q * kernelL k := by
  rw [kernelL,char_mul,Nat.cast_mul,kernelL,kernelL,div_mul_div_comm]

theorem walk_step (t : ℕ) : walk (t+1) = walk t + char2 (t+1) := by
  unfold walk char2 chi valid
  norm_num
  split_ifs <;> first | omega | norm_num

theorem walk_bounds (t : ℕ) : 0 ≤ walk t ∧ walk t ≤ 2 := by
  unfold walk
  split_ifs <;> norm_num

theorem series_step (t : ℕ) :
    series (t+1) - walk (t+1)/((t:ℝ)+1) = series t - walk t/((t:ℝ)+1) := by
  rw [series, sum_Icc_succ_top (by omega),kernelL,walk_step,series,Nat.cast_add,Nat.cast_one]
  ring


theorem series_sandwich {u v : ℕ} (h : u ≤ v) :
    series u - walk u/((u:ℝ)+1) ≤ series v ∧
    series v ≤ series u + (2-walk u)/((u:ℝ)+1) := by
  have h₁ : Monotone (fun t : ℕ => series t - walk t/((t:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [← series_step]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (walk_bounds _).1 (by positivity)
      (by push_cast; linarith)) _
  have h₂ : Antitone (fun t : ℕ => series t + (2-walk t)/((t:ℝ)+1)) := by
    apply antitone_nat_of_succ_le
    intro t
    have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr (walk_bounds (t+1)).2)
      (by positivity : 0 < (t:ℝ)+1) (show (t:ℝ)+1 ≤ ↑(t+1:ℕ)+1 by push_cast; linarith)
    apply le_trans (add_le_add_right hh (series (t+1)))
    rw [sub_div,sub_div]
    linarith [series_step t]
  constructor
  · exact (h₁ h).trans (sub_le_self _ (div_nonneg (walk_bounds _).1 (by positivity)))
  · exact le_trans (le_add_of_nonneg_right (div_nonneg
      (sub_nonneg.mpr (walk_bounds v).2) (by positivity))) (h₂ h)

theorem series_pos {u : ℕ} (hu : 1 ≤ u) : 1/2 ≤ series u := by
  apply le_trans _ (series_sandwich hu).1
  norm_num [series,walk,kernelL,char2,chi,valid]

theorem series_abs (u : ℕ) : |series u| ≤ 2 := by
  have h := series_sandwich (Nat.zero_le u)
  norm_num [series,walk] at h
  rw [abs_le]
  unfold series
  constructor <;> linarith

theorem series_diff {u v : ℕ} (h : u ≤ v) :
    |series v-series u| ≤ 2/((u:ℝ)+1) := by
  have he := series_sandwich h
  have ha := div_le_div_of_nonneg_right (walk_bounds u).2 (by positivity : (0:ℝ) ≤ u+1)
  have hb := div_le_div_of_nonneg_right (sub_le_self (2:ℝ) (walk_bounds u).1)
    (by positivity : (0:ℝ) ≤ u+1)
  rw [abs_le]
  constructor <;> linarith


theorem hyp_sum {M : Type} [AddCommMonoid M] (D : ℕ) (f : ℕ → ℕ → M) :
    ∑ d ∈ Icc 1 D, ∑ q ∈ d.divisors, f q (d/q) =
      ∑ q ∈ Icc 1 D, ∑ k ∈ Icc 1 (D/q), f q k := by
  rw [sum_sigma' _ (fun d => Nat.divisors d) (fun d q => f q (d/q)),
      sum_sigma' _ (fun q => Icc 1 (D/q)) f]
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,q⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at *
    obtain ⟨⟨hd,hD⟩,he,_⟩ := hz
    have hq := Nat.pos_of_dvd_of_pos he hd
    have h := Nat.le_of_dvd hd he
    exact ⟨⟨hq,h.trans hD⟩,Nat.div_pos h hq,Nat.div_le_div_right hD⟩
  · rintro ⟨q,k⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at *
    obtain ⟨⟨hq,_⟩,hk,he⟩ := hz
    have h := Nat.mul_pos hq hk
    exact ⟨⟨h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp he⟩,dvd_mul_right ..,h.ne'⟩
  · rintro ⟨d,q⟩ hz
    simp only [mem_sigma,Nat.mem_divisors] at hz
    simp only [show q*(d/q)=d from Nat.mul_div_cancel' hz.2.1]
  · rintro ⟨q,k⟩ hz
    simp only [mem_sigma,mem_Icc] at hz
    simp only [Nat.mul_div_cancel_left k hz.1.1]
  · intro _ _; rfl

def trace (n q x : ℕ) := kernelL q * (ram q (8*x^4) (8*n+1)).re
def cut (n x : ℕ) := Nat.sqrt (8*(n-x^4))
def segment (n q x : ℕ) := trace n q x * series (cut n x / q)

theorem expand_div {d n x : ℕ} (hd : 0 < d) :
    (∑ q ∈ d.divisors, trace n q x * kernelL (d/q)) =
    if 8*x^4 ≡ 8*n+1 [MOD d] then char2 d else 0 := by
  have he (q : ℕ) (hq : q ∈ d.divisors) :
      trace n q x * kernelL (d/q) = kernelL d * (ram q (8*x^4) (8*n+1)).re := by
    rw [trace,mul_right_comm,← kernel_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
  rw [sum_congr rfl he,← mul_sum,← Complex.re_sum,ram_all hd]
  split
  · rw [Complex.natCast_re,kernelL,div_mul_cancel₀ _ (by positivity)]
  · simp


theorem char_complement {m d : ℕ} (hm : m%8 = 1) (hd : d ∣ m) :
    char2 (m/d) = char2 d := by
  have hv : d*(m/d)%8 = 1 := by rw [Nat.mul_div_cancel' hd,hm]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → b.val = a.val := by decide
  have he := hh ⟨d%8,by omega⟩ ⟨m/d%8,by omega⟩ hv
  change m/d%8 = d%8 at he
  unfold char2 chi valid
  simp only [he,show m/d%2=d%2 by omega]

def below (m : ℕ) := ∑ d ∈ m.divisors, if d^2 < m then char2 d else 0
def midpoint (m : ℕ) := ∑ d ∈ m.divisors, if d^2 = m then char2 d else 0

theorem pair_fold {m : ℕ} (hm : m%8 = 1) : ∑ d ∈ m.divisors, char2 d = 2*below m + midpoint m := by
  have hm' : m ≠ 0 := by omega
  have he (d : ℕ) (hd : d ∈ m.divisors) : m/d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hm'⟩
  have hv (d : ℕ) (hd : d ∈ m.divisors) : m/(m/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm'
  have hh : (∑ d ∈ m.divisors, if (m/d)^2 < m then char2 (m/d) else 0) = below m := by
    exact sum_bij' (fun d _ => m/d) (fun d _ => m/d) he he hv hv (fun _ _ => rfl)
  rw [two_mul,← hh]
  conv_rhs => lhs; rhs; rw [hh]
  unfold below midpoint
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hm₁ := Nat.mul_div_cancel' hd'
  have hd₁ : 0 < d := Nat.pos_of_dvd_of_pos hd' (by omega)
  have hm₂ : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) hd') hd₁
  rw [char_complement hm hd']
  rcases lt_trichotomy d (m/d) with h|h|h
  · rw [if_neg (by nlinarith : ¬ (m/d)^2 < m),if_pos (by nlinarith : d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring
  · have he : d^2 = m := by nlinarith
    rw [← h,if_neg (not_lt.mpr he.ge),if_pos he]
    ring
  · rw [if_pos (by nlinarith : (m/d)^2 < m),if_neg (by nlinarith : ¬d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring


theorem below_exact {x n : ℕ} (hx : x^4 < n) {D : ℕ} (hD : cut n x ≤ D) :
    below (res n x) = ∑ q ∈ Icc 1 D, segment n q x := by
  have h : {d ∈ (res n x).divisors | d^2 < res n x} =
      {d ∈ Icc 1 (cut n x) | 8*x^4 ≡ 8*n+1 [MOD d]} := by
    ext d
    have hp : 0 < res n x := by unfold res; omega
    have hv : 8*x^4 ≡ 8*n+1 [MOD d] ↔ d ∣ res n x := by
      rw [Nat.modEq_iff_dvd' (by omega),show res n x=8*n+1-8*x^4 by unfold res; omega]
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,cut,Nat.le_sqrt',hv]
    unfold res at *
    refine ⟨fun ⟨⟨hd,_⟩,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hp,by omega⟩,hd⟩,
      fun ⟨⟨_,hl⟩,hd⟩ => ⟨⟨hd,hp.ne'⟩,by omega⟩⟩
  rw [below,← sum_filter,h,sum_filter]
  have he := hyp_sum (cut n x) (fun q k => trace n q x * kernelL k)
  simp_rw [← mul_sum] at he
  rw [sum_congr rfl (fun d hd => (expand_div (n:=n) (x:=x) (mem_Icc.mp hd).1).symm),he]
  apply sum_subset (Icc_subset_Icc_right hD)
  intro q hq hq'
  have hlt : cut n x < q := by simp only [mem_Icc] at *; omega
  simp [Nat.div_eq_of_lt hlt]


theorem pair_sigma {m : ℕ} (hm : m%8=1) :
    (sigma 2 m:ℝ) = 2*below m + midpoint m := by
  rw [← pair_fold hm,sigma,Int.cast_sum]
  exact sum_congr rfl fun d hd => by
    rw [char2,if_pos (odd_dvd (by omega : m%2=1) (Nat.mem_divisors.mp hd).1)]

theorem midpoint_low (m : ℕ) : -1 ≤ midpoint m := by
  unfold midpoint
  rw [← sum_filter]
  have h : #{d ∈ m.divisors | d^2=m} ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₁ := sum_le_sum (s := {d ∈ m.divisors | d^2=m})
    (f := fun _ => (-1:ℝ)) (g := char2) (fun d _ => (abs_le.mp (char_abs d)).1)
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((#{d ∈ m.divisors | d^2=m}):ℝ) ≤ 1 := by exact_mod_cast h
  linarith

theorem mid_pair {n x : ℕ} (hx : x^4 < n) (hm : midpoint (res n x) ≠ 0) :
    ∃ y, P n x y := by
  have hs : ∃ d, d^2 = res n x := by
    by_contra! h
    exact hm (sum_eq_zero fun d _ => if_neg (h d))
  obtain ⟨d,hd⟩ := hs
  unfold res at hd
  have h₀ := square_cases d
  have h₁ : 3 ≤ d := by
    by_contra! h
    interval_cases d <;> omega
  exact ⟨_,p_of_odd (x := x) (z := 0) (Nat.odd_iff.mpr (by omega : d%2=1)) h₁ (by omega)⟩

theorem mid_sum {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n) :
    -1 ≤ ∑ x ∈ s, midpoint (res n x) := by
  by_cases hz : ∃ x ∈ s, midpoint (res n x) ≠ 0
  · obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy⟩ := mid_pair (hs x hx) he
    rw [sum_eq_single_of_mem x hx]
    · exact midpoint_low _
    · intro u hu hne
      by_contra hc
      obtain ⟨v,hv⟩ := mid_pair (hs u hu) hc
      exact h (ofTwo hv hy (.inl hne))
  · push Not at hz
    rw [sum_eq_zero hz]
    norm_num

def part (H n : ℕ) (T : Finset ℕ) := ∑ q ∈ T, ∑ x ∈ range H, segment n q x

theorem part_bound {n H D : ℕ} (hn : ¬GoalAt n) (hh : H^4 ≤ n) (hd : (8*n).sqrt ≤ D) :
    part H n (Icc 1 D) ≤ 5/2 := by
  have hx : ∀ x ∈ range H, x^4 < n := fun x h =>
    lt_of_lt_of_le (Nat.pow_lt_pow_left (mem_range.mp h) (by decide)) hh
  have h₁ := first_bound hn hx
  have h₂ := mid_sum hn hx
  have h₃ : (∑ x ∈ range H, (sigma 2 (res n x):ℝ)) ≤ 4 := by
    rw [← Int.cast_sum]
    exact_mod_cast h₁
  have hq (x : ℕ) : cut n x ≤ D := (Nat.sqrt_le_sqrt (by omega : 8*(n-x^4) ≤ 8*n)).trans hd
  simp_rw [fun x => pair_sigma (by unfold res; omega : res n x%8=1)] at h₃
  rw [sum_add_distrib,← mul_sum,sum_congr rfl (fun x h => below_exact (hx x h) (hq x)),
    sum_comm] at h₃
  unfold part
  linarith

end
end Arc
end A262954
