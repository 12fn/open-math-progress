import R5bx
open OMA.S_oeis_a262954
namespace A262954
namespace Plenty
open Finset Wave

theorem shell_small {T w B b : ℕ} {F : Finset ℕ}
    (hT : Mesh.tax 10000000000000000001 ≤ T) (ht : 4000000001 ≤ T)
    (hw : 2*T ≤ w) (hB : 4000000001*w ≤ B) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ Few n) :
    F.card ≤ 2^(B-999999981*w) := by
  let u := b/4000000001
  have h₁ : 4000000001*u ≤ b := Nat.mul_div_le b _
  have h₂ : b < 4000000001*(u+1) := Nat.lt_mul_div_succ _ (by decide)
  by_cases h : u < T
  · have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
    exact ((card_le_card he).trans_eq (card_range _)).trans (Nat.pow_le_pow_right (by decide)
      (by omega))
  have hu := le_of_not_gt h
  have hh := Plenty.dyadic hT (ht.trans hu) hu h₁ h₂ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^u)^999999982)
  apply hh.trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem all_shells {T w B X : ℕ}
    (hT : Mesh.tax 10000000000000000001 ≤ T) (ht : 4000000001 ≤ T)
    (hw : 2*T ≤ w) (hB : 4000000001*w ≤ B) (hB' : B < 4000000001*(w+1))
    (hx : X < 2^B) :
    (exceptions X).card ≤ 2^(B-999999980*w) := by
  classical
  let F := (exceptions X).image Nat.succ
  have h₀ (n) (hn : n ∈ F) : 0 < n ∧ n < 2^B ∧ Few n := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hf⟩ := mem_filter.mp hm
    exact ⟨Nat.succ_pos _,lt_of_le_of_lt (mem_range.mp hm) hx,hf⟩
  have he (i) (hi : i ∈ range B) :
      #{n ∈ F | Nat.log 2 n = i} ≤ 2^(B-999999981*w) := by
    apply shell_small hT ht hw hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (h₀ n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(h₀ n hn).2.2⟩
  have hs := sum_le_sum he
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.log_lt_of_lt_pow (h₀ n hn).1.ne' (h₀ n hn).2.1)),
    sum_const,card_range,smul_eq_mul] at hs
  have hh : B ≤ 2^w := by have := Repeat.param6 (show 4096 ≤ w by omega); omega
  have hh' := hs.trans (Nat.mul_le_mul_right _ hh)
  rw [← pow_add,show w+(B-999999981*w) = B-999999980*w by omega] at hh'
  unfold F at hh'
  rwa [card_image_of_injective _ Nat.succ_injective] at hh'


theorem exceptional :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (exceptions X).card^100000000 ≤ X^75000001 := by
  obtain ⟨T,hT,ht⟩ : ∃ T : ℕ, Mesh.tax 10000000000000000001 ≤ T ∧ 4000000001 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4000000001*(2*T)),?_⟩
  intro X hx
  let B := Nat.log 2 X+1
  let w := B/4000000001
  have hl : 4000000001*(2*T) ≤ B := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have hw : 2*T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4000000001*w ≤ B := Nat.mul_div_le _ _
  have hb' : B < 4000000001*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^B := Nat.lt_pow_succ_log_self (by decide) _
  have hp := all_shells hT ht hw hb hb' h₁
  have hh : 2^(B-1) ≤ X := by
    unfold B
    rw [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) hx).ne'
  apply (Nat.pow_le_pow_left hp 100000000).trans
  apply le_trans _ (Nat.pow_le_pow_left hh 75000001)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)


end Plenty

end A262954
