import D47
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def scale (K : ℕ) : ℝ := 12/(base K)^4

theorem scale_pos (K : ℕ) : 0 < scale K := by
  have := base_pos K
  unfold scale
  positivity

theorem moment (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ t : ZMod P, corr A Y t ^ r) ≤ 60*P*scale K^r := by
  have hh := sum_rows g hk hy hn hv hr hs
  let f := fun x : ℕ => ((x:ℝ)*(base K*log Y)^4)^r
  have h : Monotone f := by
    intro a b hab
    unfold f
    gcongr
  have he := (transport g hp f h (fun x => by unfold f;positivity)).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hb := base_pos K
  have hP : (P:ℝ) = 5*N := by exact_mod_cast hp
  have hq : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((P:ℝ)*base K^4)^r)
  rw [sum_mul, mul_assoc (60*_),← mul_pow]
  have hs' (t : ZMod P) :
      corr A Y t ^ r * ((P:ℝ)*base K^4)^r = f (differences A t).card := by
    rw [← mul_pow,corr]
    unfold f
    congr 1
    field_simp
  simp_rw [hs']
  apply he.trans
  rw [show scale K*(P*base K^4)=12*(P:ℝ) by unfold scale;field_simp]
  rw [← mul_assoc]
  exact mul_le_mul (by linarith only [hP,Nat.cast_nonneg (α := ℝ) N])
    (by gcongr;omega) (by positivity) (by positivity)

end

end A239428.Spectrum
