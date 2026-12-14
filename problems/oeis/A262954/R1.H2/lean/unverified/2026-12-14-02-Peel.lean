import ForceQ
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open Mesh
variable {J : Finset ℕ} {E : ℕ}

def bare (n L X : ℕ) (J : Finset ℕ) := ∑ q ∈ Icc 1 X \ J, raw n L q

theorem hyper (X q : ℕ) (hq : 0<q) :
    Icc 1 (X/q) = (Icc 1 X).filter (fun k => k*q ≤ X) := by
  ext k
  rw [mem_filter,mem_Icc,mem_Icc,← Nat.le_div_iff_mul_le hq]
  exact ⟨fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self X q)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem peel (n L X : ℕ) (J : Finset ℕ) :
    sumQ n L X (Icc 1 X \ J) = ∑ k ∈ Icc 1 X, bare n L (X/k) J * kernelL k := by
  have he (q) (h : q ∈ Icc 1 X \ J) : raw n L q * series (X/q) =
      ∑ k ∈ Icc 1 X, if k*q ≤ X then raw n L q * kernelL k else 0 := by
    rw [series,hyper X q (mem_Icc.mp (mem_sdiff.mp h).1).1,mul_sum,sum_filter]
  rw [sumQ,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← sum_filter,bare,hyper X k (mem_Icc.mp hk).1,sum_mul]
  congr 1
  ext q
  simp only [mem_filter,mem_sdiff,mul_comm k q,and_left_comm,and_comm]

theorem peel_bound (h : ∀ u ≤ X, |bare n L u J| ≤ B) (hb : 0 ≤ B) :
    |sumQ n L X (Icc 1 X \ J)| ≤ B * har X := by
  rw [peel,har_eq,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul,kernelL,abs_div,Nat.abs_cast]
  exact mul_le_mul (h _ (Nat.div_le_self ..))
    (div_le_div_of_nonneg_right (char_abs _) (by positivity)) (by positivity) hb

theorem har_pos (hx : 0<X) : 0<har X := by
  have he : har 1 = 1 := by simp [har]
  exact lt_of_lt_of_le (by rw [he]; norm_num) (har_mono (show 1≤X from hx))

theorem force_bare (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hf : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ L ≤ size n, ∃ X ≤ 5*scale n,
      (size n:ℝ)/(128*E*har (5*scale n)) < |bare n L X J| := by
  obtain ⟨l,hl,i,_,hi,h⟩ := outside hn hj hb hy hs hf
  have hd := har_pos (show 0<5*scale n by have := size_scale n; have := size_min hn; omega)
  by_contra! h'
  have hh := peel_bound (fun u hu => h' l hl u (hu.trans hi)) (by positivity)
  have hu := hh.trans (mul_le_mul_of_nonneg_left (har_mono hi) (by positivity))
  rw [← div_div,div_mul_cancel₀ _ hd.ne'] at hu
  exact h.not_ge hu

end
end A262954.BoxSum
