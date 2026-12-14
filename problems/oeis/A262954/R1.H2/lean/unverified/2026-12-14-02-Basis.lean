import VoteRow
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def coord (n H i : ℕ) : ℝ := (point n i:ℝ)/(2*H)
variable {f g : ℕ → ℝ}
inductive Poly (n H : ℕ) : ℕ → ℝ → (ℕ → ℝ) → Prop where
  | single (j : ℕ) (u : ℝ) : Poly n H j |u| (fun i => u*(coord n H i)^j)
  | add {f g : ℕ → ℝ} {j : ℕ} {u v : ℝ} : Poly n H j u f → Poly n H j v g → Poly n H j (u+v) (fun i => f i+g i)
  | up {f : ℕ → ℝ} {j k : ℕ} {u v : ℝ} : Poly n H j u f → j≤k → u≤v → Poly n H k v f

theorem Poly.nn (hf : Poly n H j u f) : 0 ≤ u := by
  induction hf with
  | single => exact abs_nonneg _
  | add _ _ hf hg => exact add_nonneg hf hg
  | up _ _ h ih => exact ih.trans h

theorem Poly.const (hu : |u| ≤ v) : Poly n H j v (fun _ => u) := by
  simpa only [pow_zero,mul_one] using (Poly.single (n:=n) (H:=H) 0 u).up (Nat.zero_le j) hu

theorem Poly.left (hg : Poly n H k v g) (u : ℝ) (j : ℕ) :
    Poly n H (j+k) (|u| * v) (fun i => u*(coord n H i)^j*g i) := by
  induction hg with
  | single k w =>
    have he (i : ℕ) : u*coord n H i^j*(w*coord n H i^k) = (u*w)*coord n H i^(j+k) := by
      rw [pow_add];ring
    simp_rw [he,← abs_mul]
    exact single _ _
  | add _ _ hf hg =>
    simp_rw [mul_add]
    exact hf.add hg
  | up _ h₁ h₂ ih =>
    exact ih.up (by omega) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem Poly.mul (hf : Poly n H j u f) (hg : Poly n H k v g) :
    Poly n H (j+k) (u*v) (fun i => f i*g i) := by
  induction hf with
  | single => exact hg.left _ _
  | add _ _ hf hh =>
    simp_rw [add_mul]
    exact hf.add hh
  | up _ h₁ h₂ ih =>
    exact ih.up (by omega) (mul_le_mul_of_nonneg_right h₂ hg.nn)

theorem Poly.pow (hf : Poly n H j u f) (k : ℕ) :
    Poly n H (j*k) (u^k) (fun i => f i^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact const (by norm_num)
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem Poly.sum {α : Type} (S : Finset α) {w : α → ℝ} {F : α → ℕ → ℝ}
    (h : ∀ x ∈ S, Poly n H j (w x) (F x)) :
    Poly n H j (∑ x ∈ S,w x) (fun i => ∑ x ∈ S,F x i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact const (by simp)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun x hx => h x (mem_insert_of_mem hx))

end
end A262954.Majority
