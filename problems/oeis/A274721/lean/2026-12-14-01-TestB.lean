import TestA
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def size (n d : ℕ) (P : GaussianInt[X]) :=
  weight (taylor (α^n) (P.map ι)) d n

theorem vanishing_of_eval {z : ℂ} (hc : Short n c) (hd : P.natDegree ≤ d)
    (he : (P.map ι).eval (beta c) = z)
    (hw : ‖z‖ * ‖ι (J^n*c)‖^d < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  rw [map_integralEval ι hd hc',← beta,he,norm_mul,norm_pow] at hl
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_pow,mul_left_comm] at hw
  exact hw.not_ge (le_mul_of_one_le_right (by positivity) hl)

theorem vanishes (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  have ht : (taylor (α^n) (P.map ι)).natDegree ≤ d := by
    rw [natDegree_taylor]
    exact natDegree_map_le.trans hd
  have h := weight_bound ht (norm_nonneg _) (length_bound hc hn) (dist_eq hc)
  rw [taylor_eval,sub_add_cancel] at h
  exact vanishing_of_eval hc hd rfl (h.trans_lt hw)

theorem vanishes_complex (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    (P.map ι).eval (beta c) = 0 := by
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have e := map_integralEval ι hd hc'
  rw [vanishes hc hn hd hw,map_zero,← beta] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hc')

theorem common_root {K : Type*} [Field K] {p q : K[X]} {x : K}
    (hp : p.eval x = 0) (hq : q.eval x = 0) : ¬ IsCoprime p q := by
  intro he
  exact (he.map (evalRingHom x)).ne_zero_or_ne_zero.elim (· hp) (· hq)

def Small (n d : ℕ) (P : GaussianInt[X]) : Prop :=
  P.natDegree ≤ d ∧ size n d P < (Real.sqrt 17 ^ n)^d

open OMA.S_oeis_a274721

theorem from_pair (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ IsCoprime (P.map ι) (Q.map ι)) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,⟨hp,sp⟩,⟨hq,sq⟩,cop⟩ := cover n (exception_large e)
  exact common_root (vanishes_complex hc hn hp sp) (vanishes_complex hc hn hq sq) cop

end
end OMA.A274721.Interpolation.SmallPoly
