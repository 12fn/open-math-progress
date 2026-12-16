import J16
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

theorem local_pressure (he : 0 < ε) (B : ℝ) :
    ∃ k : ℕ, ∀ᶠ n in atTop, (2:ℝ)^(order n-k) ≤ ε*n ∧
      (a n ≤ 1 → ∀ b : ℝ, 0 ≤ b → β n b ≤ B →
        (1-ε)*n ≤ rise (corr b) n (order n-k)*log n^4) := by
  let c := 3+B^2/2
  have hc : 1 ≤ c := by unfold c;linarith only [sq_nonneg B]
  have hc' : 0 < c := zero_lt_one.trans_le hc
  let δ := min 1 (ε/c)
  have hd : 0 < δ := by unfold δ;positivity
  have hm : c*δ ≤ ε := (le_div_iff₀' hc').mp (min_le_right _ _)
  have hl : δ ≤ ε := (le_mul_of_one_le_left hd.le hc).trans hm
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  refine ⟨k,?_⟩
  filter_upwards [concentrate hd (min_le_left _ _) B ((div_lt_iff₀' hd).mp hk).le] with n hn
  refine ⟨hn.1.trans (mul_le_mul_of_nonneg_right hl (by positivity)),?_⟩
  intro ha b hb hu
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) (Nat.cast_nonneg n)).trans
    (hn.2 ha b hb hu)

theorem via_center
    (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n →
      ∃ (b : ℝ) (i : ℕ), 2 + rise (base b) n i + rise (corr b) n i < avg C n i) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply remaining
  intro n hn hp ht hf hc
  obtain ⟨b,i,hi⟩ := h n hn hp ht hf hc
  by_contra! ha
  rw [avg_C] at hi
  linarith only [hi,must_vary ha i,variation_bound b n i]

end
end A239428.Center
