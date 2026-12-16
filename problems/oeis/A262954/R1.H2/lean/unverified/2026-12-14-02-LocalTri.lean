import LocalTable
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem first_eq (k : ℕ) : 2 * (∑ j ∈ range (k+1), (j+1)) = (k+1)*(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,mul_add,ih];ring

theorem moment_eq (k : ℕ) :
    3 * (∑ j ∈ range (k+1), j*(j+1)) = k*(k+1)*(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,mul_add,ih];ring

def triangle (a j : ℕ) := if j≤a/3 then j+1 else 0

theorem cut_triangle (a : ℕ) (F : ℕ → ℕ → ℕ) (h : ∀ j, F j 0 = 0) :
    ∑ j ∈ range (a+1), F j (triangle a j) = ∑ j ∈ range (a/3+1), F j (j+1) := by
  rw [← sum_subset (f:=fun j => F j (triangle a j))
    (range_mono (show a/3+1 ≤ a+1 by omega)) (by
      intro j hj hn
      rw [mem_range] at hn
      rw [triangle,if_neg (by omega),h])]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [triangle,if_pos (by omega)]

theorem cert_all (a : ℕ) : ∃ N f g, cert a N f g := by
  rcases lt_or_ge a 12 with ha|ha
  · exact ⟨_,_,_,cert_table ha⟩
  let k := a/3
  let N := ∑ j ∈ range (k+1), (j+1)
  have hk : 4≤k := by unfold k;omega
  have hl : 3*k≤a ∧ a+1≤3*(k+1) := by unfold k;omega
  have hn : 2*N=(k+1)*(k+2) := first_eq k
  have ht : a+1 ≤ N := by nlinarith [hl.2]
  have he : ∑ j ∈ range (a+1), triangle a j = N :=
    cut_triangle a (fun _ v => v) (fun _ => rfl)
  refine ⟨N,triangle a,triangle a,by omega,he,he.le,?_,?_⟩
  · have hr : 3*(∑ j ∈ range (a+1), j*triangle a j) = 2*k*N := by
      rw [cut_triangle a (fun j v => j*v) (fun _ => mul_zero _),moment_eq]
      change k*(k+1)*(k+2)=2*k*N
      rw [mul_assoc,← hn];ring
    have he' := Nat.mul_le_mul_right N hl.1
    linarith only [hr,he',Nat.zero_le (k*N)]
  intro j hj
  rw [triangle];split
  · rw [pow_succ',← mul_assoc,mul_comm (a+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  simp

theorem cert_real (a : ℕ) : ∃ f g : ℕ → ℝ,
    (∀ i, 0≤f i ∧ 0≤g i) ∧ ∑ i ∈ range (a+1), f i = 1 ∧
    ∑ i ∈ range (a+1), g i ≤ 1 ∧
    ∑ i ∈ range (a+1), (i:ℝ)*f i ≤ 61/250*a ∧
    ∀ i ∈ range (a+1), (a+1:ℝ)*(f i)^11 ≤ (i+1:ℝ)*(g i)^10 := by
  obtain ⟨N,f,g,hN,hf,hg,hx,he⟩ := cert_all a
  have hp : 0<(N:ℝ) := by positivity
  refine ⟨fun i => f i/(N:ℝ),fun i => g i/(N:ℝ),fun i => ⟨by positivity,by positivity⟩,?_,?_,?_,?_⟩
  · rw [← sum_div,div_eq_iff hp.ne',one_mul]
    exact_mod_cast hf
  · rw [← sum_div,div_le_iff₀ hp,one_mul]
    exact_mod_cast hg
  · simp only [← mul_div_assoc,← sum_div]
    rw [div_le_iff₀ hp]
    have h : 250*(∑ j ∈ range (a+1), (j:ℝ)*f j) ≤ 61*a*N := by exact_mod_cast hx
    linarith
  intro i hi
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ' (N:ℝ) 10,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_right_comm _ _ (N:ℝ)]
  exact_mod_cast he i hi

end
end A262954.Window
