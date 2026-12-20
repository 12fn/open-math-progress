import Model

/-! Real certificate bounds and homogenization identities. See proof.md §2. -/
namespace Half
noncomputable section

def eps : ℝ := 1 / 10^34
def ρ : ℝ := 1 / 10^20

structure Good (p : V) (w : P → V) (b : Mat ℝ) : Prop where
  frame : p (0,true) = 0 ∧ 1 < 2*p (0,false) ∧ 1 < 2*p (1,false) ∧ 1 < 2*p (1,true)
  coord : ∀ i, |p i| ≤ 3
  radius : ∀ a, 1 < 10 * rad p a
  gap : ∀ a c, a = c ∨ 1 < |rad p a - rad p c| * 100
  pair : ∀ a j, if j = (a,false) then w a j = 0 else
    0 < w a j ∧ w a j ≤ 2 ∧ 1 ≤ 2*sq p a j ∧
    |sq p a j * w a j ^ 2 - 1| ≤ eps
  residual : ∀ i, |res 1 p w i| ≤ eps
  matrix : ∀ i k, |b i k| ≤ 3
  approx : ∀ i k, |defect 1 b (jac 1 p w) i k| ≤ 1/10^6

lemma d_s (s : ℝ) (p : V) (a j u) :
    d (s • p) a j u = s * d p a j u := by
  simp [d]
  ring

lemma sq_s (s : ℝ) (p : V) (a j) :
    sq (s • p) a j = s^2 * sq p a j := by
  simp only [sq, d_s]
  ring

lemma rad_s (s : ℝ) (p : V) (a) :
    rad (s • p) a = s^2 * rad p a := by
  simp [rad]
  ring

lemma res_s (s : ℝ) (p : V) (w : P → V) (i) :
    res s (s • p) (s • w) i = s^4 * res 1 p w i := by
  simp only [res, total_eq, d_s, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intros
    ring

lemma jac_s (s : ℝ) (p : V) (w : P → V) :
    jac s (s • p) (s • w) = s^7 • jac 1 p w := by
  funext i k
  simp only [jac, total_eq, coef, d_s, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · split <;> ring
  · apply Finset.sum_congr rfl
    intros
    split <;> ring

lemma defect_s (s : ℝ) (p : V) (w : P → V) (b : Mat ℝ) (i k) :
    defect s (s • b) (jac s (s • p) (s • w)) i k =
      s^8 * defect 1 b (jac 1 p w) i k := by
  rw [jac_s]
  simp only [defect, total_eq, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · split <;> ring
  · apply Finset.sum_congr rfl
    intros
    ring

def liftV (v : I → ℤ) : V := fun i => (v i : ℝ) / S

lemma recover (v : I → ℤ) : (fun i => (v i : ℝ)) = (S : ℝ) • liftV v := by
  funext i
  simp [liftV, S]
  ring

lemma recoverM {α : Type} (v : α → I → ℤ) :
    (fun a i => (v a i : ℝ)) = (S : ℝ) • (fun a => liftV (v a)) := by
  funext a
  exact recover _

lemma castSq (v : I → ℤ) (a j) :
    (↑(sq v a j) : ℝ) = sq (fun i => (v i : ℝ)) a j := by
  simp [sq, d, sg, apply_ite (Int.cast : ℤ → ℝ)]

lemma castRad (v : I → ℤ) (a) :
    (↑(rad v a) : ℝ) = rad (fun i => (v i : ℝ)) a := by
  simp [rad]

lemma castRes (v : I → ℤ) (t : P → I → ℤ) (i) :
    (↑(res S v t i) : ℝ) = res (S : ℝ) (fun k => (v k : ℝ)) (fun a k => (t a k : ℝ)) i := by
  simp [res, total_eq, d, sg, penalty, apply_ite (Int.cast : ℤ → ℝ)]

lemma castDef (v : I → ℤ) (t : P → I → ℤ) (c : Mat ℤ) (i k) :
    (↑(defect S c (jac S v t) i k) : ℝ) =
      defect (S : ℝ) (fun j l => (c j l : ℝ))
        (jac (S : ℝ) (fun l => (v l : ℝ)) (fun a l => (t a l : ℝ))) i k := by
  simp [defect, jac, coef, inc, total_eq, d, sg, penalty, apply_ite (Int.cast : ℤ → ℝ)]

end
end Half
