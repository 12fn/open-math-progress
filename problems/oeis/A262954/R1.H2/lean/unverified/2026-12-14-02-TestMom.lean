import Sweep
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def trial (n r j i : ℕ) :=
  (coord n (2*lenA n) i - coord n (2*lenA n) r)*(coord n (2*lenA n) i)^j

def moment (n c j : ℕ) := filtered n c (fun i => (coord n (2*lenA n) i)^j)

theorem trial_poly (hr : r < 2*lenA n) (j : ℕ) :
    Poly n (2*lenA n) (j+1) 2 (trial n r j) := by
  have h₁ : |-coord n (2*lenA n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord n (2*lenA n)).add (Poly.const h₁)).mul
    ((single_coord n (2*lenA n)).pow j)
  rw [one_mul,add_comm 1 j,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num] at h₂
  unfold trial
  simpa only [sub_eq_add_neg] using h₂

theorem trial_eq (n c r j : ℕ) :
    filtered n c (trial n r j) =
      moment n c (j+1) - (coord n (2*lenA n) r:ℂ) * moment n c j := by
  let H := 2*lenA n
  let V := kept c n H (spanT n) (12*bits n) (win n)
  have he : mask (trial n r j) V = fun i =>
      mask (fun l => coord n H l^(j+1)) V i +
        (-(coord n H r:ℂ))*mask (fun l => coord n H l^j) V i := by
    funext i
    simp only [mask,trial,H,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,pow_succ]
    ring
  unfold moment filtered
  rw [he,Spectrum.smear_add,smear_mul,neg_mul,sub_eq_add_neg]

def locked (n r : ℕ) := ∀ c : ℕ, c=1 ∨ c=2 → ∀ j<bits n,
  ‖moment n c (j+1) - (coord n (2*lenA n) r:ℂ)*moment n c j‖ ≤ 2/(↑(8*n+1:ℕ):ℝ)

theorem recurrence (hn : 40000000<n) (hr : blank n (2*lenA n) r) (ht : r<2*lenA n) :
    locked n r := by
  intro c hc j hj
  rw [← trial_eq]
  exact filtered_bound hn hr hc (trial_poly ht j) hj (by simp [trial])

theorem aligned (hn : 40000000<n) (hf : ¬GoalAt n) :
    ∃ r<2*lenA n, locked n r := by
  obtain ⟨r,hr,h⟩ := one_blank hf (box hn) (by have := length_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr⟩

def suspect (n : ℕ) :=
  probe n 1 ≤ 10 ∧ probe n 2 ≤ 10 ∧ ∃ r<2*lenA n, locked n r

theorem forced (hn : 40000000<n) (hf : ¬GoalAt n) : suspect n :=
  ⟨both hn hf (.inl rfl),both hn hf (.inr rfl),aligned hn hf⟩

theorem sufficient (hs : ∀ n : ℕ, 40000000<n → Remaining.admissible n →
    suspect n → 2 ≤ OMA.S_oeis_a262954.a n) :
    ∀ n : ℕ, 3000<n → GoalAt n := by
  apply Twist.equivalent.mpr
  intro n hn ha hf
  have h := hs n hn ha (forced hn ((Twist.failure_iff (by omega)).mpr hf))
  rw [← Twist.lone_iff,← Twist.none_iff] at hf
  omega

end
end A262954.Majority
