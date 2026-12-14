import Updated
open OMA.S_oeis_a262954
namespace A262954

namespace Short
open Finset Local Sift DivSum Wave
noncomputable section

def single (c n d : ℕ) : ℚ :=
  if d%2=1 then (chi c d:ℚ) * (blocked n d).card / d else 0

@[simp] theorem single_one (c n : ℕ) : single c n 1 = 1 := by
  simp [single,chi,valid]

theorem single_mul {r s : ℕ} (h : r.Coprime s) (c n : ℕ) :
    single c n (r*s) = single c n r * single c n s := by
  by_cases ho : r*s%2 = 1
  · have hr := odd_dvd ho (dvd_mul_right ..)
    have hs := odd_dvd ho (dvd_mul_left ..)
    simp only [single,if_pos ho,if_pos hr,if_pos hs,
      blocked_mul (by omega : 0 < r) (by omega : 0 < s) h,chi_mul c hr hs]
    push_cast
    rw [div_mul_div_comm]
    ring
  · have ht : r%2 ≠ 1 ∨ s%2 ≠ 1 := by
      rw [Nat.mul_mod] at ho
      by_contra! he
      simp [he] at ho
    rcases ht with ht|ht <;> simp [single,ho,ht]

theorem single_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (c n : ℕ) (hu : 4*u ≤ k) : |single c n (p^(k+1))| ≤ 8/(p:ℚ)^(u+1) := by
  have h₁ := root_bound (k := k+1) hp h₂ n u (by omega)
  rw [Nat.add_sub_add_right] at h₁
  have hi : (blocked n (p^(k+1))).card ≤ 8*p^(k-u) :=
    h₁.trans (Nat.mul_le_mul_right _ (by decide))
  unfold single
  split
  · have hc : |(chi c (p^(k+1)):ℚ)| = 1 := by unfold chi; split <;> norm_num
    rw [abs_div,abs_mul,hc,one_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      Nat.cast_pow]
    have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : ((blocked n (p^(k+1))).card:ℚ) ≤ 8*(p:ℚ)^(k-u) := by exact_mod_cast hi
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [mul_assoc,← pow_add,show k-u+(u+1) = k+1 by omega]
  · positivity


theorem single_pow {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c n k : ℕ) :
    single c n (p^k) = (chi c p:ℚ)^k * ratio n p k := by
  have ho (i : ℕ) : p^i%2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow)
  have hm (i : ℕ) : chi c (p^i) = (chi c p)^i := by
    induction i with
    | zero => simp [chi,valid]
    | succ i ih =>
      rw [pow_succ,chi_mul c (ho i) (hp.eq_two_or_odd.resolve_left h₂),ih,pow_succ]
  rw [single,if_pos (ho _),hm,ratio]
  push_cast
  ring


@[simp] theorem single_start (c n p : ℕ) : partialSum (single c n) p 0 = 1 := by
  simp [partialSum]

theorem single_step (c n p k : ℕ) :
    partialSum (single c n) p (k+1) =
      partialSum (single c n) p k + single c n (p^(k+1)) := sum_range_succ ..

theorem single_inert {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    {c : ℕ} (hv : ¬valid c p) (n k : ℕ) :
    let A := 1-ratio n p 1
    ((-1:ℚ)^(k+1) = 1 ∧ A + ratio n p (k+1) ≤ partialSum (single c n) p (k+1)) ∨
    ((-1:ℚ)^(k+1) = -1 ∧ A ≤ partialSum (single c n) p (k+1)) := by
  have he : (chi c p:ℚ) = -1 := by simp [chi,hv]
  dsimp only
  induction k with
  | zero =>
    right
    rw [single_step,single_start,single_pow hp h₂,he]
    constructor <;> norm_num
  | succ k ih =>
    rw [single_step,single_pow hp h₂,he,pow_succ (-1:ℚ) (k+1)]
    rcases ih with ⟨h,ih⟩|⟨h,ih⟩
    · right
      rw [h,one_mul]
      exact ⟨rfl,by linarith [ratio_anti hp n (k+1)]⟩
    · left
      rw [h,neg_mul_neg,one_mul]
      exact ⟨rfl,by linarith⟩


theorem single_min {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c n k : ℕ) :
    1 - ratio n p 1 ≤ partialSum (single c n) p k := by
  have hr (i : ℕ) : 0 ≤ ratio n p i := by unfold ratio; positivity
  by_cases hv : valid c p
  · induction k with
    | zero => rw [single_start]; exact sub_le_self _ (hr 1)
    | succ k ih =>
      have he : (chi c p:ℚ) = 1 := by simp [chi,hv]
      rw [single_step,single_pow hp h₂,he,one_pow,one_mul]
      exact ih.trans (le_add_of_nonneg_right (hr _))
  cases k with
  | zero => rw [single_start]; exact sub_le_self _ (hr 1)
  | succ k =>
    rcases single_inert hp h₂ hv n k with ⟨_,h⟩|⟨_,h⟩
    · exact (le_add_of_nonneg_right (hr _)).trans h
    · exact h

theorem loss_small {p : ℕ} (hp : p.Prime) :
    1/5 ≤ 1-(loss p:ℚ)/p ∧ 1-4/(p:ℚ) ≤ 1-(loss p:ℚ)/p := by
  have h : loss p ≤ 4 ∧ 5 * loss p ≤ 4 * p := by
    unfold loss
    split <;> omega
  have ht : 5 * (loss p:ℚ) ≤ 4*p := by exact_mod_cast h.2
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.pos
  refine ⟨?_,sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast h.1) hp'.le) _⟩
  field_simp
  linarith

theorem single_minor {p : ℕ} (hp : p.Prime) (c n k : ℕ) :
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ partialSum (single c n) p k := by
  refine ⟨le_trans (by norm_num : (0:ℚ) ≤ 1/5) (loss_small hp).1,?_⟩
  by_cases h₂ : p=2
  · subst p
    have h (i : ℕ) : partialSum (single c n) 2 i = 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [single_step,ih]
        have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
        simp [single,he]
    simp [loss,h]
  apply le_trans _ (single_min hp h₂ c n k)
  have hv := block_valid (n:=n) hp h₂
  have hm : (blocked n p).card ≤ loss p := by
    rw [loss,if_neg h₂]
    exact le_min hv.2.1 (Nat.le_sub_one_of_lt hv.2.2.1)
  rw [ratio,pow_one,pow_one]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)) _


def signedWeight (c n : ℕ) : Weight where
  val := single c n
  unit := single_one c n
  mul h := single_mul h c n
  lower hp k :=
    ⟨(loss_small hp).1.trans (single_minor hp c n k).2,
      (loss_small hp).2.trans (single_minor hp c n k).2⟩
  minor hp := single_minor hp c n
  major hp hb := weighted_sum hb (single c n) (fun h => single_bound hp (by omega) c n h)

theorem center_eq (n d : ℕ) : 2 * center n d = single 1 n d + single 2 n d := by
  by_cases ho : d%2=1
  · simp only [single,if_pos ho,center]
    have he : (chi 1 d:ℚ) + chi 2 d = 2 * bias d := by exact_mod_cast chi_both ho
    rw [← add_div,← add_mul,he]
    ring
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [single,center,he,ho]

theorem selected (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, center n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  refine ⟨t,ht,hs,fun n => ?_⟩
  have hv (c : ℕ) : 1 ≤ 2^(120*j+1) * ∑ d ∈ t, single c n d := h (signedWeight c n)
  have he : 2 * ∑ d ∈ t, center n d = (∑ d ∈ t, single 1 n d) + ∑ d ∈ t, single 2 n d := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => center_eq .. 
  linarith only [hv 1,hv 2,congrArg (fun x : ℚ => 2^(120*j+1)*x) he]


end
end Short
end A262954
