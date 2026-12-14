import V15
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

def fullCost (A : ℕ) := (↑(16*(A*A)^48:ℕ):ℝ)+shellCost A

theorem cost (A : ℕ) : 0 ≤ shellCost A := by
  have := coef_pos 8
  unfold shellCost
  positivity

theorem whole (A : ℕ) : 0 ≤ fullCost A := add_nonneg (by positivity) (cost A)

def initial (A t n : ℕ) := ∃ r < A*t, first n r ∧ ¬plentiful A n r

theorem grow (h : Scale A t) :
    (2:ℝ)*(t:ℝ)^24*Real.log t^8 ≤ (↑(2*t:ℕ):ℝ)^24 * Real.log (↑(2*t:ℕ):ℝ)^8 := by
  have hh := Real.log_le_log (by exact_mod_cast h.tp : (0:ℝ) < t)
    (by exact_mod_cast (show t ≤ 2*t by omega) : (t:ℝ) ≤ ↑(2*t:ℕ))
  refine mul_le_mul ?_ (pow_le_pow_left₀ h.log.le hh 8) (by positivity) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem doubled (h : Scale A A) (j : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, initial A (2^j*A) n) :
    (S.card:ℝ) ≤ fullCost A * (↑(2^j*A:ℕ):ℝ)^24 * Real.log (↑(2^j*A:ℕ):ℝ)^8 := by
  induction j generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hs ⊢
    have he : S ⊆ range (16*(A*A)^48) := by
      intro n hn
      obtain ⟨r,hr,hi,_⟩ := hs n hn
      exact mem_range.mpr (hi.2.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 48)))
    have ht := card_le_card he
    rw [card_range] at ht
    have he : (S.card:ℝ) ≤ fullCost A := (Nat.cast_le.mpr ht).trans
      (le_add_of_nonneg_right (cost A))
    have h₀ : (1:ℝ) ≤ A := by exact_mod_cast h.pos
    have h₁ : 1 ≤ Real.log A := by linarith [h.lo]
    exact (he.trans (le_mul_of_one_le_right (whole _) (one_le_pow₀ h₀))).trans
      (le_mul_of_one_le_right (mul_nonneg (whole _) (by positivity)) (one_le_pow₀ h₁))
  | succ j ih =>
    rw [show 2^(j+1)*A=2*(2^j*A) by rw [pow_succ',mul_assoc]] at hs ⊢
    let t := 2^j*A
    have ht : Scale A t := ⟨h.big,h.ample,Nat.le_mul_of_pos_left _ (by positivity)⟩
    let U := S.filter (initial A t)
    let V := S \ U
    have hu := ih U (fun _ hn => (mem_filter.mp hn).2)
    have hv : (V.card:ℝ) ≤ shellCost A * (t:ℝ)^24 * Real.log t^8 := by
      apply ht.shell
      intro n hn
      obtain ⟨hn,hne⟩ := mem_sdiff.mp hn
      obtain ⟨r,hr,hi,hf⟩ := hs n hn
      exact ⟨r,le_of_not_gt (fun ha => hne (mem_filter.mpr ⟨hn,r,ha,hi,hf⟩)),
        by change r < A*(2*t) at hr;rw [show 2*A*t=A*(2*t) by ring];exact hr,hi,hf⟩
    have he : (V.card:ℝ)+U.card=S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show U ⊆ S from filter_subset ..)
    have hc : shellCost A ≤ fullCost A := le_add_of_nonneg_left (by positivity)
    have hh := hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
    change (U.card:ℝ) ≤ fullCost A * (t:ℝ)^24 * Real.log t^8 at hu
    change (S.card:ℝ) ≤ fullCost A * (↑(2*t:ℕ):ℝ)^24 * Real.log (↑(2*t:ℕ):ℝ)^8
    linarith only [hh,hu,he,mul_le_mul_of_nonneg_left (grow ht) (whole A)]

end
end A262954.Shorten
