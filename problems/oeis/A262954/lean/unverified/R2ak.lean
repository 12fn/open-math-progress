import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace Short
open Finset Local Sift Moment DivSum Repeat
noncomputable section

theorem total_multiples {s R : ℕ} (hs : 0 < s) :
    (∑ d ∈ Icc 1 R, if s ∣ d then s else 0) ≤ R := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply le_trans _ (Nat.div_mul_le_self R s)
  apply Nat.mul_le_mul_right
  have h : (Icc 1 (R/s)).card = R/s := by simp
  rw [← h]
  apply card_le_card_of_injOn (fun d => d/s)
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    have hp := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp.1 he) hs,
      Nat.div_le_div_right hp.2⟩
  · intro a ha b hb he
    change a/s = b/s at he
    rw [← Nat.div_mul_cancel (mem_filter.mp ha).2,he,
      Nat.div_mul_cancel (mem_filter.mp hb).2]


theorem support_charge {K R d : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hr : R ≤ K^1000000000) (hd : d ∈ Icc 1 R) (ho : d%2=1) (n : ℕ) :
    (blocked n d).card ≤ K^2 * ∑ s ∈ listS K n, if s ∣ d then s else 0 := by
  have hp : 0 < K := by omega
  have hl := (mem_Icc.mp hd).2.trans hr
  obtain ⟨s,hs,h₁,h₂⟩ := split_root ho n
  obtain ⟨hd',hne⟩ := Nat.mem_divisors.mp hs
  have hv := Nat.pos_of_ne_zero hne
  have hs' := Nat.pos_of_dvd_of_pos hd' hv
  have hm := list_contains hs' ((Nat.le_of_dvd hv hd').trans hl) h₁
  apply (Nat.le_mul_of_pos_left _ (height_spec hs').1).trans
  apply h₂.trans
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (hx _ (hl.trans
    (Nat.pow_le_pow_right hp (by decide)))) 2)
  have hi := single_le_sum (f:=fun a : ℕ => if a ∣ d then a else 0)
    (fun _ _ => Nat.zero_le _) hm
  rwa [if_pos hd'] at hi


theorem sum_roots {K n R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000) :
    (∑ d ∈ Icc 1 R, if d%2=1 then (blocked n d).card else 0) ≤ R*K^4 := by
  apply le_trans (b:=∑ d ∈ Icc 1 R, K^2 * ∑ s ∈ listS K n, if s ∣ d then s else 0)
  · apply sum_le_sum
    intro d hd
    split
    · exact support_charge hk hx hr hd ‹_› n
    · exact Nat.zero_le _
  rw [← mul_sum,sum_comm]
  have h : (∑ s ∈ listS K n, ∑ d ∈ Icc 1 R, if s ∣ d then s else 0) ≤
      ∑ _s ∈ listS K n, R := sum_le_sum fun _ hs => total_multiples (list_pos hs)
  rw [sum_const,smul_eq_mul] at h
  exact (Nat.mul_le_mul_left (K^2) (h.trans
    (Nat.mul_le_mul_right R (list_size hk hx hn)))).trans_eq (by ring)


theorem class_error {n H d r : ℕ} (ho : d%2=1) (hr : r < d) :
    |(#{i ∈ candidates n H (primesTo 0) | (phase n+2*i)%d = r}:ℚ) - H/(d:ℚ)| ≤ 1 := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) hr
  have hz : primesTo 0 = ∅ := by
    ext p
    simp only [mem_primesTo,notMem_empty,iff_false]
    rintro ⟨hp,hp',_⟩
    have := hp'.two_le; omega
  simp only [he,candidates,filter_class hj,hz]
  simpa [survivors] using len_error (H:=H) (r:=j) (show 0 < d by omega)


theorem block_error {n H d : ℕ} (ho : d%2=1) (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    |((block n d (screen n H 0)).card:ℚ) - (blocked n d).card * ((H:ℚ)/d)| ≤
      (blocked n d).card := by
  rw [block_indices (by omega) hn,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (r : ℕ) : ℚ := #{i ∈ candidates n H (primesTo 0) | (phase n+2*i)%d = r}
  have he : |∑ r ∈ blocked n d, (C r - H/(d:ℚ))| ≤ ∑ _r ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
      class_error ho (mem_range.mp (mem_filter.mp hr).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


def center (n d : ℕ) : ℚ := (bias d:ℚ) * (blocked n d).card / d

def actual (n H d : ℕ) : ℚ := (bias d:ℚ) * (block n d (screen n H 0)).card

theorem one_error {n H d : ℕ} (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    |actual n H d - H*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  unfold actual center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/d)) by ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (block_error ho hn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]


def initial (n R : ℕ) : ℚ := ∑ d ∈ Icc 1 R, center n d

def tailScore (n H R : ℕ) : ℚ :=
  ∑ d ∈ Icc (R+1) (bound n), actual n H d

theorem first_error {K n H R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000)
    (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    |(∑ d ∈ Icc 1 R, actual n H d) - H*initial n R| ≤ (R:ℚ)*K^4 := by
  rw [initial,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hs := sum_roots hk hx hn hr
  apply le_trans _ (Nat.cast_le (α:=ℚ) |>.mpr hs |>.trans_eq (by push_cast; rfl))
  rw [Nat.cast_sum]
  exact sum_le_sum fun _ hd => one_error <|
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp hd).2 2) _) hh


theorem score_cut {n H R : ℕ} (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    (score n (screen n H 0):ℚ) =
      tailScore n H R + ∑ d ∈ Icc 1 R, actual n H d := by
  have hr : R ≤ bound n := by
    rw [bound,Nat.le_sqrt,← sq]
    omega
  have hs : Icc 1 R ⊆ Icc 1 (bound n) :=
    fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hr⟩
  have he : Icc (R+1) (bound n) = Icc 1 (bound n) \ Icc 1 R := by
    ext d
    simp only [mem_sdiff,mem_Icc]
    omega
  rw [tailScore,he,sum_sdiff hs,score]
  simp [actual]


theorem forced_tail {K n H R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000)
    (hh : 8*(2*H)^4 + R^2 ≤ 8*n) (hf : ¬ GoalAt n) :
    tailScore n H R ≤ 1 + (R:ℚ)*K^4 - H*initial n R := by
  have he : ∀ x ∈ screen n H 0, eligible n x :=
    fun _ h => (screen_spec (by omega : (2*H)^4 ≤ n) h).1
  have hi : score n (screen n H 0) ≤ 1 := by
    by_contra! ht
    exact hf (via_sharp he (by omega))
  have hv : (score n (screen n H 0):ℚ) ≤ 1 := by exact_mod_cast hi
  rw [score_cut hh] at hv
  linarith only [hv,(abs_le.mp (first_error hk hx hn hr hh)).1]

end
end Short

end A262954
