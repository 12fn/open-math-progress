import WideF
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}
def trial (n r j i : ℕ) :=
  (coord 1 (height n) i - coord 1 (height n) r)*(coord 1 (height n) i)^j

def moment (n c j : ℕ) := sample n c (fun i => (coord 1 (height n) i)^j)

theorem trial_poly (hr : r < height n) (j : ℕ) :
    Poly 1 (height n) (j+1) 2 (trial n r j) := by
  have h₁ : |-coord 1 (height n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord 1 (height n)).add (Majority.Poly.const h₁)).mul
    ((single_coord 1 (height n)).pow j)
  rw [one_mul,add_comm 1 j,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num] at h₂
  unfold trial
  simpa only [sub_eq_add_neg] using h₂

theorem trial_eq (n c r j : ℕ) :
    sample n c (trial n r j) =
      moment n c (j+1) - (coord 1 (height n) r:ℂ) * moment n c j := by
  let H := height n
  let V := kept c n H (spanT n) (12*bits n) (grid n)
  have he : mask (trial n r j) V = fun i =>
      mask (fun l => coord 1 H l^(j+1)) V i +
        (-(coord 1 H r:ℂ))*mask (fun l => coord 1 H l^j) V i := by
    funext i
    simp only [mask,trial,H,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,pow_succ]
    ring
  unfold moment sample
  rw [he,Spectrum.smear_add,smear_mul,neg_mul,sub_eq_add_neg]


theorem location (n r : ℕ) : coord 1 (height n) r = r/(height n:ℝ) := by
  unfold coord
  rw [show point 1 r=2*r by simp [point,phase],Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)

def locked (n r : ℕ) := ∀ c : ℕ, c=1 ∨ c=2 → ∀ j<bits n,
  ‖moment n c (j+1) - (↑(r/(height n:ℝ)):ℂ)*moment n c j‖ ≤ 2/(↑(8*n+1:ℕ):ℝ)

theorem recurrence (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n) :
    locked n r := by
  intro c hc j hj
  rw [← location,← trial_eq]
  exact tiny hn hr hc (trial_poly ht j) hj (by simp [trial])

theorem aligned (hn : 40000000<n) (hf : ¬GoalAt n) :
    ∃ r<height n, locked n r := by
  obtain ⟨r,hr,h⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr⟩

def Z (n j : ℕ) := moment n 1 j + moment n 2 j
def defect (n : ℕ) := Z n 0 * Z n 2 - Z n 1 ^ 2

theorem rank (hn : 40000000<n) (hf : ¬GoalAt n) :
    ‖defect n‖ ≤ (‖Z n 0‖ + ‖Z n 1‖)*(4/(↑(8*n+1:ℕ):ℝ)) := by
  obtain ⟨r,hr,h⟩ := aligned hn hf
  let z : ℂ := ↑(r/(height n:ℝ))
  have hh (j) (hj : j<bits n) :
      ‖Z n (j+1) - z * Z n j‖ ≤ 4/(↑(8*n+1:ℕ):ℝ) := by
    rw [Z,Z,mul_add,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add (h 1 (.inl rfl) j hj) (h 2 (.inr rfl) j hj)).trans_eq
      (by ring))
  have hb : 1 < bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))
  rw [show defect n = Z n 0*(Z n 2-z*Z n 1)-Z n 1*(Z n 1-z*Z n 0) by unfold defect; ring,add_mul]
  apply (norm_sub_le ..).trans
  rw [_root_.norm_mul,_root_.norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hh 1 hb) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hh 0 (by omega)) (norm_nonneg _))

def singular (n : ℕ) := ‖defect n‖ ≤ (‖Z n 0‖ + ‖Z n 1‖)*(4/(↑(8*n+1:ℕ):ℝ))

theorem sufficient (hs : ∀ n : ℕ, 40000000<n → Remaining.admissible n →
    singular n → (∃ r<height n, locked n r) → Majority.suspect n →
    2 ≤ OMA.S_oeis_a262954.a n) :
    ∀ n : ℕ, 3000<n → GoalAt n := by
  apply Twist.equivalent.mpr
  intro n hn ha hf
  have hh := (Twist.failure_iff (by omega)).mpr hf
  have h := hs n hn ha (rank hn hh) (aligned hn hh) (Majority.forced hn hh)
  rw [← Twist.lone_iff,← Twist.none_iff] at hf
  omega

end
end A262954.Wide
