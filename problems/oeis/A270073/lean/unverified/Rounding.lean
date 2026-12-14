import Cutoff
namespace FourSquareRefinement.Spin

lemma ceiling {x n : ℤ} (hx : 0<x) (hn : 0<n) :
    ∃ k : ℤ, 0<k ∧ n ≤ k*x ∧ (k-1)*x<n := by
  let k := (n+x-1)/x
  have he : (n+x-1)%x+x*k=n+x-1 := Int.emod_add_mul_ediv _ _
  have hl := Int.emod_nonneg (n+x-1) hx.ne'
  have hu := Int.emod_lt_of_pos (n+x-1) hx
  have hb : n ≤ k*x := by linarith
  exact ⟨k,pos_of_mul_pos_left (hn.trans_le hb) hx.le,hb,by linarith⟩

lemma roundLow {R n M D : ℤ} (hn : 0<n) (hr : 0<R) (hl : 16*R<n)
    (hd : n*M=R^2+D) (hm : 3*D ≤ n*M) :
    ∃ k : ℤ, 0<k ∧ 2*(k^2*M) ≤ n ∧ 2*(n-2*k*R+k^2*M) ≤ n := by
  obtain ⟨k,hk,h₁,h₂⟩ := ceiling (by omega : 0<2*R) hn
  have hu : 16*(k*R) ≤ 9*n := by linarith
  have h₃ : (16*(k*R))^2 ≤ (9*n)^2 := by gcongr
  have h₄ : 2*n*M ≤ 3*R^2 := by linarith
  have h₅ : 2*(k^2*M) ≤ n := by
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg k),sq_nonneg n]
  exact ⟨k,hk,h₅,by linarith⟩

lemma roundHigh {R n M D : ℤ} (hn : 1000000<n) (hr : 2*R≤n) (hl : n≤16*R)
    (hd : n*M=R^2+D) (hu : D ≤ 1000*n) :
    ∃ k : ℤ, 0<k ∧ 2*(k^2*M) ≤ n ∧ 2*(n-2*k*R+k^2*M) ≤ n := by
  have hp : 0<R := by omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceiling (by omega : 0<3*R) (by omega : 0<n)
  have hc : k≤ 6 := by nlinarith
  have h₃ : 3*(k*R) ≤ 2*n := by
    by_cases h : k=1
    · rw [h]; linarith
    have : 2≤k := by omega
    nlinarith
  have h₄ : (3*(k*R))^2 ≤ (2*n)^2 := by gcongr
  have h₅ : (3*(n-k*R))^2 ≤ (2*n)^2 := by
    have : 0 ≤ n-k*R := by linarith
    gcongr ?_ ^ 2
    linarith
  have h₆ : k^2*D ≤ 36000*n := by
    calc
      _ ≤ 6^2*(1000*n) := mul_le_mul_of_nonneg_right
        (show k^2 ≤ 6^2 by gcongr) (by omega : 0≤1000*n) |>.trans' (mul_le_mul_of_nonneg_left hu (sq_nonneg k))
      _ = _ := by ring
  have h₇ := mul_le_mul_of_nonneg_right hn.le (by omega : 0≤n)
  refine ⟨k,hk,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ (show 0<n by omega) <;>
    linarith [congrArg (fun z => k^2*z) hd]

end FourSquareRefinement.Spin
