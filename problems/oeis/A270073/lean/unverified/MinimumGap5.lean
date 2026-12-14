import MinimumAlg5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def value (f : Spin) : ℤ := first (A f) (B f) (C f)
def test (n : ℕ) (f : Spin) : Prop :=
  pivot f≠0 ∧ (n:ℤ)*|pivot f|<f.c^2 ∧
  ∃ r : ℤ, r ∣ 2*pivot f ∧ allowed (A f) (C f) r.natAbs ∧ value f=r^2*n

lemma gap (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2) :
    (4*pivot f^2*n)^2<A f*C f-B f^2 := by
  rw [det]
  have hu := pow_lt_pow_left₀ hw (by positivity) (by decide : 2≠0)
  rw [mul_pow,sq_abs,← pow_mul] at hu
  have hk : 4*f.c^4≤f.K := by
    unfold K
    linarith [sq_nonneg (f.a*f.b-f.c*f.d),sq_nonneg (f.a*f.b+f.c*f.d),
      show 0≤4*f.a^4+f.b^4+f.d^4 by positivity]
  rw [show (4*pivot f^2*n)^2=4*pivot f^2*(4*((n:ℤ)^2*pivot f^2)) by ring]
  exact mul_lt_mul_of_pos_left (by norm_num at hu;linarith) (by positivity)

lemma test_result (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2) :
    Result (A f) (B f) (C f) (value f) := by
  exact algorithm _ _ _ (by unfold A;positivity)
    (lt_of_le_of_lt (sq_nonneg _) (gap hm hw))

lemma small_rep (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2)
    (hM : M ∣ pivot f) (hn : 0<n)
    (he : form (A f) (B f) (C f) x y=4*M^2*n) :
    ∃ i : ℤ, value f*i^2=4*M^2*n := by
  have hp : M≠0 := fun h => hm (by simpa [h] using hM)
  have h₁ : M^2≤pivot f^2 :=
    Int.le_of_dvd (sq_pos_of_ne_zero hm) (pow_dvd_pow_of_dvd hM 2)
  have hh : (4*M^2*n)^2≤(4*pivot f^2*n)^2 := by gcongr
  obtain ⟨i,hi⟩ := (test_result hm hw).small x y (by rw [he];positivity)
    (by rw [he];exact hh.trans_lt (gap hm hw))
  exact ⟨i,hi.symm.trans he⟩

end FourSquareRefinement.Minimum
