import R3d
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def sign4 (d : ℕ) : ℝ := if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0
def walk4 (d : ℕ) : ℝ := if d%4=1 ∨ d%4=2 then 1 else 0

theorem step4 (d : ℕ) : walk4 (d+1) = walk4 d + sign4 (d+1) := by
  unfold walk4 sign4
  split_ifs <;> first | omega | norm_num

theorem bound4 (d : ℕ) : 0 ≤ walk4 d ∧ walk4 d ≤ 1 := by
  unfold walk4; split <;> norm_num

theorem sign4_abs (d : ℕ) : |sign4 d| ≤ 1 := by
  unfold sign4; split_ifs <;> norm_num

theorem sign4_mul (d e : ℕ) : sign4 (d*e) = sign4 d * sign4 e := by
  unfold sign4
  rw [Nat.mul_mod]
  have h := Nat.mod_lt d (by decide : 0 < 4)
  have h' := Nat.mod_lt e (by decide : 0 < 4)
  interval_cases (d%4) <;> interval_cases (e%4) <;> norm_num

def series (f : ℕ → ℝ) (N : ℕ) := ∑ j ∈ Icc 1 N, sign4 j * f j

theorem variation {f : ℕ → ℝ} {N M : ℕ} (h : N ≤ M)
    (hf : ∀ j ≥ N, f (j+2) ≤ f (j+1)) (hp : 0 ≤ f (M+1)) :
    series f N - walk4 N*f (N+1) ≤ series f M ∧
    series f M ≤ series f N + (1-walk4 N)*f (N+1) := by
  have hi : series f N - walk4 N*f (N+1) ≤ series f M - walk4 M*f (M+1) ∧
      series f M + (1-walk4 M)*f (M+1) ≤ series f N + (1-walk4 N)*f (N+1) := by
    induction M, h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have hs : series f (j+1) = series f j + sign4 (j+1)*f (j+1) := sum_Icc_succ_top (by omega) _
      have ht := ih (hp.trans (hf j hj))
      have ha := mul_le_mul_of_nonneg_left (hf j hj) (bound4 (j+1)).1
      have hb := mul_le_mul_of_nonneg_left (hf j hj) (sub_nonneg.mpr (bound4 (j+1)).2)
      rw [step4] at ha hb
      rw [hs,step4]
      constructor <;> linarith only [ht.1,ht.2,ha,hb]
  exact ⟨hi.1.trans (sub_le_self _ (mul_nonneg (bound4 _).1 hp)),
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bound4 _).2) hp)).trans hi.2⟩


def reciprocal (n : ℕ) : ℝ := 1/n
def logRec (n : ℕ) : ℝ := Real.log n/n

theorem reciprocal_variation {N M : ℕ} (h : N ≤ M) :
    |series reciprocal M - series reciprocal N| ≤ 1/((N:ℝ)+1) := by
  have ha (j : ℕ) (_ : N ≤ j) : reciprocal (j+2) ≤ reciprocal (j+1) := by
    unfold reciprocal
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hv := variation h ha (by unfold reciprocal; positivity)
  have hp : 0 ≤ reciprocal (N+1) := by unfold reciprocal; positivity
  have hh := mul_le_of_le_one_left hp (bound4 N).2
  have hs := mul_le_of_le_one_left hp (sub_le_self 1 (bound4 N).1)
  rw [abs_le,← show reciprocal (N+1)=1/((N:ℝ)+1) by simp [reciprocal]]
  change -reciprocal (N+1) ≤ _ ∧ _ ≤ reciprocal (N+1)
  constructor <;> linarith only [hv.1,hv.2,hh,hs]

theorem reciprocal_pos {N : ℕ} (hn : 1 ≤ N) :
    1/2 ≤ series reciprocal N := by
  have hv := (abs_le.mp (reciprocal_variation hn)).1
  have he : series reciprocal 1 = 1 := by norm_num [series,reciprocal,sign4]
  rw [he] at hv
  norm_num at hv
  linarith


theorem logRec_bound (j : ℕ) (hj : 0 < j) : 0 ≤ logRec j ∧ logRec j ≤ 1 := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold logRec
  exact ⟨div_nonneg (Real.log_nonneg h) (by positivity), (div_le_iff₀ (by positivity)).mpr
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < j by positivity)])⟩

theorem logRec_anti (j : ℕ) (hj : 2 ≤ j) : logRec (j+2) ≤ logRec (j+1) := by
  let a := ((j:ℝ)+1)
  have h₁ : 3 ≤ a := by unfold a; linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
  have hp : 0 < a := by linarith
  have h₂ : 1 ≤ Real.log a := le_trans (by linarith [Real.log_three_gt_d9])
    (Real.log_le_log (by norm_num : (0:ℝ) < 3) h₁)
  have h := Real.log_le_sub_one_of_pos (show 0 < (a+1)/a by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at h
  have h₃ : Real.log (a+1) - Real.log a ≤ 1/a :=
    h.trans_eq (by field_simp; ring)
  rw [le_div_iff₀ hp] at h₃
  unfold logRec
  rw [show j+2=j+1+1 by rfl,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  change Real.log (a+1)/(a+1) ≤ Real.log a/a
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith

theorem twisted_abs (N : ℕ) : |series logRec N| ≤ 3 := by
  have h (j : ℕ) : |series logRec j| ≤ (j:ℝ) := by
    unfold series
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans (b:=∑ _i ∈ Icc 1 j, (1:ℝ))
    · apply sum_le_sum
      intro i hi
      obtain ⟨hp,hl⟩ := logRec_bound i (mem_Icc.mp hi).1
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_one₀ (sign4_abs _) hp hl
    · simp
  by_cases hn : N ≤ 2
  · exact (h N).trans (by exact_mod_cast (show N ≤ 3 by omega))
  have hv := variation (lt_of_not_ge hn).le logRec_anti (logRec_bound _ (Nat.succ_pos N)).1
  have he := abs_le.mp (h 2)
  norm_num [walk4] at hv he
  rw [abs_le]
  constructor <;> linarith [(logRec_bound 3 (by decide)).2]


theorem psi_bound (N : ℕ) : ∑ q ∈ Icc 1 N, Λ q ≤ 7*(N:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi,Nat.floor_natCast,show Ioc 0 N = Icc 1 N by ext; simp; omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (by positivity))

theorem twisted_eq (N : ℕ) :
    series logRec N = ∑ q ∈ Icc 1 N, sign4 q * Λ q / q * series reciprocal (N/q) := by
  let f (q j : ℕ) := sign4 q * Λ q / q * (sign4 j * reciprocal j)
  have hh (d q : ℕ) (hq : q ∈ d.divisors) :
      f q (d/q) = sign4 d * Λ q / d := by
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1
    have hi : sign4 d = sign4 q * sign4 (d/q) := by rw [← sign4_mul,he]
    have hj : (q:ℝ)*↑(d/q:ℕ) = d := by exact_mod_cast he
    unfold f reciprocal
    rw [hi,← hj]
    ring
  have h₁ : series logRec N = ∑ d ∈ Icc 1 N, ∑ q ∈ d.divisors, f q (d/q) := by
    apply sum_congr rfl
    intro d _
    rw [sum_congr rfl (hh d),← sum_div,← mul_sum,vonMangoldt_sum,logRec,mul_div_assoc]
  rw [h₁,Arc.hyp_sum]
  simp only [series,mul_sum,f]

theorem floor_recip {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    1/((↑(N/q:ℕ):ℝ)+1) ≤ (q:ℝ)/N := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.lt_mul_div_succ N hq).le


def twisted (N : ℕ) := ∑ q ∈ Icc 1 N, sign4 q * Λ q / q

theorem twisted_error {N : ℕ} (hn : 0 < N) :
    |twisted N * series reciprocal N - series logRec N| ≤ 7 := by
  rw [twisted,twisted_eq,sum_mul,← sum_sub_distrib]
  have h₀ : (0:ℝ) < N := by positivity
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ q ∈ Icc 1 N, Λ q / N)
  · apply sum_le_sum
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    rw [← mul_sub,abs_mul]
    have h₁ := (reciprocal_variation (Nat.div_le_self N q)).trans (floor_recip hn hp)
    have h₂ : |sign4 q * Λ q / q| ≤ Λ q / q := by
      rw [abs_div,abs_mul,abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left vonMangoldt_nonneg (sign4_abs q)) (by positivity)
    apply le_trans (mul_le_mul h₂ h₁ (abs_nonneg _)
      (div_nonneg vonMangoldt_nonneg (by positivity)))
    exact le_of_eq (by field_simp)
  rw [← sum_div,div_le_iff₀ h₀]
  exact psi_bound N

theorem twisted_le {N : ℕ} (hn : 0 < N) : |twisted N| ≤ 20 := by
  have hv := abs_le.mp (twisted_error hn)
  have he := abs_le.mp (twisted_abs N)
  have h : |twisted N * series reciprocal N| ≤ 10 :=
    abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul] at h
  have hs := (reciprocal_pos hn).trans (le_abs_self _)
  linarith only [h,mul_le_mul_of_nonneg_left hs (abs_nonneg (twisted N))]


theorem log_eq (N : ℕ) :
    (∑ q ∈ Icc 1 N, (↑(N/q:ℕ):ℝ) * Λ q) = ∑ d ∈ Icc 1 N, Real.log d := by
  have he := Arc.hyp_sum N (fun q _ => Λ q)
  simpa [vonMangoldt_sum] using he.symm

theorem mertens_le {N : ℕ} (hn : 0 < N) :
    ∑ q ∈ Icc 1 N, Λ q / q ≤ Real.log N + 7 := by
  have h₀ : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_right _ h₀
  rw [sum_mul,add_mul]
  have hv : ∑ q ∈ Icc 1 N, Λ q / q * N ≤
      ∑ q ∈ Icc 1 N, (↑(N/q:ℕ) * Λ q + Λ q) := by
    apply sum_le_sum
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    have h₁ : (N:ℝ) / q ≤ (↑(N/q:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N hp).le
    exact (le_of_eq (by ring : Λ q / q * N = (N:ℝ)/q * Λ q)).trans
      ((mul_le_mul_of_nonneg_right h₁ vonMangoldt_nonneg).trans_eq (by ring))
  rw [sum_add_distrib,log_eq] at hv
  apply hv.trans (add_le_add _ (psi_bound N))
  have h : ∑ d ∈ Icc 1 N, Real.log d ≤ ∑ _d ∈ Icc 1 N, Real.log N :=
    sum_le_sum fun d hd => Real.log_le_log
      (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hd).2)
  simpa [mul_comm] using h


theorem bad_mertens {N : ℕ} (hn : 0 < N) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p%4=3 ∧ p ≤ N) :
    ∑ p ∈ S, 2*Real.log p/p ≤ Real.log N + 27 := by
  let f (q : ℕ) := Λ q/q - sign4 q * Λ q / q
  have h₁ : S ⊆ Icc 1 N :=
    fun p hp => mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2.2⟩
  have he : ∑ p ∈ S, 2*Real.log p/p = ∑ p ∈ S, f p := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [vonMangoldt_apply_prime (hs p hp).1,sign4,(hs p hp).2.1]
    norm_num
    ring
  rw [he]
  apply le_trans (b:=∑ p ∈ Icc 1 N, f p)
  · apply sum_le_sum_of_subset_of_nonneg h₁
    intro p _ _
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg
      ((le_abs_self _).trans (sign4_abs p))) (by positivity))
  unfold f
  rw [sum_sub_distrib]
  have hv := (abs_le.mp (twisted_le hn)).1
  unfold twisted at hv
  linarith only [hv,mertens_le hn]


theorem fourth_pair {p : ℕ} (hp : p.Prime) (hm : p%4=3)
    {a b : ZMod p} (h : a^4=b^4) : a^2=b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  by_cases hb : b = 0
  · simpa [hb] using h
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff.mp _ ) hm
  refine ⟨a/b,?_⟩
  rw [← sq,div_pow,h]
  field_simp

theorem bad_roots {p : ℕ} (hp : p.Prime) (hm : p%4=3) (n : ℕ) :
    (blocked n p).card ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain hs|⟨x,hx⟩ := (blocked n p).eq_empty_or_nonempty
  · simp [hs]
  have hp₀ : (8:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun he => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he
      omega
    have hv := pow_ne_zero 3 (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
    norm_num at hv
    exact hv
  have ht : Set.MapsTo (Nat.cast : ℕ → ZMod p) (blocked n p)
      (Polynomial.nthRootsFinset 2 ((x:ZMod p)^2)) := by
    intro r hr
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr
      ((mem_filter.mp hr).2.trans (mem_filter.mp hx).2.symm)
    push_cast at he
    exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 2) _).mpr
      (fourth_pair hp hm (mul_left_cancel₀ hp₀ he))
  have hi : Set.InjOn (Nat.cast : ℕ → ZMod p) (blocked n p) := by
    intro r hr s hs e
    have he := (ZMod.natCast_eq_natCast_iff ..).mp e
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1)] using he
  apply le_trans (card_le_card_of_injOn _ ht hi)
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)

theorem dimension {N : ℕ} (hn : 0 < N) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p%4=3 ∧ p ≤ N) (n : ℕ) :
    ∑ p ∈ S, (blocked n p).card/(p:ℝ)*Real.log p ≤ Real.log N + 27 := by
  apply le_trans _ (bad_mertens hn hs)
  apply sum_le_sum
  intro p hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hs p hp).1.pos)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast bad_roots (hs p hp).1 (hs p hp).2.1 n) hl) (by positivity)

end
end SplitSieve

end A262954
