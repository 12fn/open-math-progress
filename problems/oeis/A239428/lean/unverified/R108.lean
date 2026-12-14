import R107
namespace A239428.Scale
open Triple OMA.S_oeis_a239428 Filter Finset

theorem drop {n i : ℕ} {c B : ℝ} (hc : 2 ≤ c) (hb : 0 ≤ B)
    (h : c*F n i+(c-2)*B*2^i < (F n (i+1):ℝ)) :
    ∃ m ∈ shell n i, (c-1)*count (m+2^i)+(c-2)*B < count m := by
  by_contra! hh
  have ht := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  have hs : ((shell n i).card:ℝ) ≤ 2^i := by exact_mod_cast shell_size n i
  have hu := mul_le_mul_of_nonneg_left (shift_le n i) (show 0 ≤ c-1 by linarith)
  have hv := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hc) hb)
  rw [split] at h
  linarith

theorem drops {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r) (hcr : c*r < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, ∃ m : ℕ,
      m+2^i ≤ n ∧ n < m+2*2^i ∧
      (c-1)*count (m+2^i)+(c-2)*r^(order n+1) < count m := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  have hr' : 0 < r := by linarith
  have hc' : 0 < c := by linarith
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor (mul_pos hc' hr') hcr)] with n hn hp
  intro ha
  obtain ⟨i,hi,h⟩ := margin hn ha hc hr (by simpa using hp)
  obtain ⟨m,hm,hh⟩ := drop hc (by positivity) h
  exact ⟨i,hi,m,(mem_shell.mp hm).1,(mem_shell.mp hm).2,hh⟩

end A239428.Scale
