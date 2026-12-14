import J2
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

variable {f : ℕ → ℝ}

theorem lag_mono (hf : Monotone f) (h₀ : ∀ k, 0 ≤ f k) (n : ℕ) :
    Antitone (atLag f n) := by
  intro x y h
  unfold atLag
  split_ifs with h₁ h₂
  · exact hf (by omega)
  · omega
  · exact h₀ _
  · exact le_rfl

theorem diff_mono (hf : Monotone f) (h₀ : ∀ k, 0 ≤ f k) (n i : ℕ) :
    diff f n i ≤ 0 := by
  rw [diff_haar]
  exact div_nonpos_of_nonpos_of_nonneg
    (sum_nonpos fun _ _ => sub_nonpos.mpr (lag_mono hf h₀ _ (Nat.le_add_right _ _))) (by positivity)

theorem diff_P (n i : ℕ) : diff P n i ≤ 0 := diff_mono P_mono P_nonneg n i

theorem diff_R (n i : ℕ) : diff R n i ≤ 0 :=
  diff_mono (fun _ _ h => by unfold R;gcongr) (by intro;unfold R;positivity) n i

theorem avg_linear {u v w : ℕ → ℝ} {s t : ℝ}
    (he : ∀ x, u x = s*v x + t*w x) (n i : ℕ) :
    avg u n i = s*avg v n i + t*avg w n i := by
  simp only [avg,last_eq,he,sum_add_distrib,← mul_sum]
  ring

theorem diff_linear {u v w : ℕ → ℝ} {s t : ℝ}
    (he : ∀ x, u x = s*v x + t*w x) (n i : ℕ) :
    diff u n i = s*diff v n i + t*diff w n i := by
  simp only [diff,avg_linear he]
  ring

theorem diff_base (b : ℝ) (n i : ℕ) :
    diff (base b) n i = 2*b*diff P n i - b^2*diff R n i := by
  simp only [sub_eq_add_neg,← neg_mul]
  exact diff_linear (by intro; simp only [base,sub_eq_add_neg,neg_mul]) _ _

theorem diff_expand (b : ℝ) (n i : ℕ) :
    changeAt n i = diff (base b) n i + diff (corr b) n i := by
  simpa only [diff_C,one_mul] using
    diff_linear (u:=C) (v:=base b) (w:=corr b) (s:=1) (t:=1)
      (by simpa using expand b) n i

theorem variation_bound (b : ℝ) (n j : ℕ) :
    variation n j ≤ rise (base b) n j + rise (corr b) n j := by
  rw [variation,rise,rise,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [diff_expand b]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
    (add_nonneg (le_max_right ..) (le_max_right ..))

end
end A239428.Center
